import RotationMixing.MixingTimes
import RotationMixing.DeterminantCorrection

/-!
# Mixing times for the determinant-corrected sampler

This file formalizes the two manuscript mixing-time corollaries for the path
sampler followed by determinant correction, with conditional Haar on
`SO(d+1)` as target.  It also exposes lower-bound helpers reused by the
determinant-corrected ordered-tree extension.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Accuracy predicates and hitting times -/

def DeterminantCorrectedNormalizedSweepAccurate (d : ℕ) (hd : 1 ≤ d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    normalizedWasserstein 2 (d + 1)
      (determinantCorrectedProcessLaw d m hd (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

def DeterminantCorrectedFrobeniusSweepAccurate (d : ℕ) (hd : 1 ≤ d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    frobeniusWasserstein 2 (d + 1)
      (determinantCorrectedProcessLaw d m hd (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

noncomputable def determinantCorrectedNormalizedSweepMixingTime (d : ℕ)
    (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying (DeterminantCorrectedNormalizedSweepAccurate d hd A eps)

noncomputable def determinantCorrectedFrobeniusSweepMixingTime (d : ℕ)
    (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying (DeterminantCorrectedFrobeniusSweepAccurate d hd A eps)

theorem determinantCorrectedNormalizedSweepMixingTime_spec {d : ℕ}
    {hd : 1 ≤ d} {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    (h : ∃ m, DeterminantCorrectedNormalizedSweepAccurate d hd A eps m) :
    DeterminantCorrectedNormalizedSweepAccurate d hd A eps
      (determinantCorrectedNormalizedSweepMixingTime d hd A eps) :=
  firstNatSatisfying_spec h

theorem determinantCorrectedNormalizedSweepMixingTime_le {d : ℕ}
    {hd : 1 ≤ d} {A : ℕ → OrthogonalMatrix (d + 1)}
    {eps : ℝ≥0∞} {m : ℕ}
    (hm : DeterminantCorrectedNormalizedSweepAccurate d hd A eps m) :
    determinantCorrectedNormalizedSweepMixingTime d hd A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem determinantCorrectedFrobeniusSweepMixingTime_le {d : ℕ}
    {hd : 1 ≤ d} {A : ℕ → OrthogonalMatrix (d + 1)}
    {eps : ℝ≥0∞} {m : ℕ}
    (hm : DeterminantCorrectedFrobeniusSweepAccurate d hd A eps m) :
    determinantCorrectedFrobeniusSweepMixingTime d hd A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

/-! ## Exact metric scaling -/

theorem determinantCorrectedFrobeniusSweepAccurate_iff_normalized
    {d m : ℕ} (hd : 1 ≤ d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    DeterminantCorrectedFrobeniusSweepAccurate d hd A eps m ↔
      DeterminantCorrectedNormalizedSweepAccurate d hd A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) m := by
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  have hst : s ≠ ∞ := by simp [s]
  constructor
  · intro h x
    apply (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).2
    rw [mul_comm, ← frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega)]
    exact h x
  · intro h x
    rw [frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega), mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).1 (h x)

theorem determinantCorrectedFrobeniusSweepMixingTime_eq_normalized_div
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) :
    determinantCorrectedFrobeniusSweepMixingTime d hd A eps =
      determinantCorrectedNormalizedSweepMixingTime d hd A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) := by
  apply firstNatSatisfying_congr
  exact fun m ↦
    determinantCorrectedFrobeniusSweepAccurate_iff_normalized hd A eps

theorem determinantCorrectedNormalizedSweepMixingTime_eq_frobenius_mul
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) :
    determinantCorrectedNormalizedSweepMixingTime d hd A eps =
      determinantCorrectedFrobeniusSweepMixingTime d hd A
        (ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps) := by
  rw [determinantCorrectedFrobeniusSweepMixingTime_eq_normalized_div]
  have hs0 : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ 0 := by positivity
  have hst : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ ∞ := by simp
  rw [show ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps =
    eps * ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) by ac_rfl]
  rw [ENNReal.mul_div_cancel_right hs0 hst]

/-! ## Deterministic starts against determinant-one Haar -/

theorem coupling_diracProba_specialOrthogonalHaarAmbient_pCost_two
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1))
    (pi : Coupling (MeasureTheory.diracProba V)
      (specialOrthogonalHaarAmbient d hd)) :
    pi.pCost 2 = ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ)) := by
  have hfst := coupling_diracProba_fst_ae V
    (specialOrthogonalHaarAmbient d hd) pi
  rw [Coupling.pCost]
  calc
    (∫⁻ z : OrthogonalMatrix (d + 1) × OrthogonalMatrix (d + 1),
        edist z.1 z.2 ^ 2 ∂(pi.joint : Measure _)) =
        ∫⁻ z : OrthogonalMatrix (d + 1) × OrthogonalMatrix (d + 1),
          edist V z.2 ^ 2 ∂(pi.joint : Measure _) := by
      apply lintegral_congr_ae
      filter_upwards [hfst] with z hz
      rw [hz]
    _ = ∫⁻ U, edist V U ^ 2
          ∂(specialOrthogonalHaarAmbient d hd : Measure _) := by
      rw [← pi.map_snd_toMeasure]
      have hcost' : AEMeasurable
          (fun U : OrthogonalMatrix (d + 1) ↦ edist V U ^ 2)
          (Measure.map Prod.snd (pi.joint : Measure
            (OrthogonalMatrix (d + 1) × OrthogonalMatrix (d + 1)))) :=
        (measurable_const_edist_sq_orthogonal V).aemeasurable
      have hsnd : AEMeasurable
          (Prod.snd : OrthogonalMatrix (d + 1) ×
            OrthogonalMatrix (d + 1) → OrthogonalMatrix (d + 1))
          (pi.joint : Measure _) := measurable_snd.aemeasurable
      exact (MeasureTheory.lintegral_map' hcost' hsnd).symm
    _ = ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ)) :=
      lintegral_edist_sq_specialOrthogonalHaarAmbient d hd V

theorem wasserstein_diracProba_specialOrthogonalHaarAmbient_two
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1)) :
    wasserstein 2 (MeasureTheory.diracProba V)
        (specialOrthogonalHaarAmbient d hd) =
      (ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ))) ^ ((2 : ℝ)⁻¹) := by
  rw [wasserstein, optimalCost, sInf_range]
  simp_rw [coupling_diracProba_specialOrthogonalHaarAmbient_pCost_two d hd V]
  simp

@[simp] theorem determinantCorrectedProcessLaw_zero_eq_diracProba
    (d : ℕ) (hd : 1 ≤ d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    determinantCorrectedProcessLaw d 0 hd A x =
      MeasureTheory.diracProba (determinantCorrection d hd (A 0 * x)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (determinantCorrection d hd)
      (processLaw d 0 A x : Measure _) =
    Measure.dirac (determinantCorrection d hd (A 0 * x))
  rw [show (processLaw d 0 A x : Measure _) = Measure.dirac (A 0 * x) by
    exact congrArg ProbabilityMeasure.toMeasure
      (processLaw_zero_eq_diracProba d A x)]
  exact Measure.map_dirac' (measurable_determinantCorrection d hd) (A 0 * x)

theorem determinantCorrectedProcessLaw_zero_normalizedWasserstein_two
    {d : ℕ} (hd : 1 ≤ d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d 0 hd A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [determinantCorrectedProcessLaw_zero_eq_diracProba,
    normalizedWasserstein, frobeniusWasserstein,
    wasserstein_diracProba_specialOrthogonalHaarAmbient_two]
  exact independent_normalized_cost_eq_sqrt_two (by omega)

theorem determinantCorrectedProcessLaw_zero_frobeniusWasserstein_two
    {d : ℕ} (hd : 1 ≤ d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d 0 hd A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega),
    determinantCorrectedProcessLaw_zero_normalizedWasserstein_two]

/-! ## Reusable conditional-Haar separation lemmas -/

/-- A finite normalized net of determinant-one centers gives the common
strong-lower witness against conditional Haar on `SO(d+1)`. -/
theorem specialOrthogonal_strongLowerWitness_le_wasserstein_one_of_cover
    (d m : ℕ) (hd : 1 ≤ d)
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1)))
    (S : Set (OrthogonalMatrix (d + 1)))
    (hSmeas : MeasurableSet S) (hmuS : (mu : Measure _) S = 1)
    (Z : Finset (OrthogonalMatrix (d + 1)))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2)
    (hZcard : Z.card ≤ strongLowerCoverCard d m (strongLowerDelta r))
    (hZS : ∀ z ∈ Z, z ∈ S)
    (hSdet : ∀ z ∈ S, z.1.det = 1)
    (hnet : ∀ y ∈ S, ∃ z ∈ Z,
      normalizedDistance y z ≤ strongLowerDelta r) :
    ENNReal.ofReal r *
        (1 - min 1
          ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
            haarSmallBallBound (d + 1)
              (strongLowerRadius r) (strongLowerCap r))) ≤
      normalizedWasserstein 1 (d + 1) mu
        (specialOrthogonalHaarAmbient d hd) := by
  let R := strongLowerRadius r
  let a := strongLowerCap r
  have hR0 : 0 < R := strongLowerRadius_pos hr0
  have hRlt : R < Real.sqrt 2 := strongLowerRadius_lt_sqrt_two hr
  have ha0 : 0 < a := strongLowerCap_pos hr0 hr
  have haR : a < 1 - R ^ 2 / 2 :=
    strongLowerCap_lt_traceThreshold hr0 hr
  let B := haarSmallBallBound (d + 1) R a
  have hball : ∀ z ∈ Z,
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent z R) ≤ B := by
    intro z hz
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d hd z (hSdet z (hZS z hz)) hR0 hRlt ha0 haR
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := mu) (target := specialOrthogonalHaarAmbient d hd) Z
    hSmeas hmuS (strongLowerDelta_pos hr).le
    (show strongLowerDelta r < R by
      dsimp [R]
      rw [strongLowerRadius, add_comm]
      linarith)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1) mu
          (specialOrthogonalHaarAmbient d hd) := by
    rw [show R - strongLowerDelta r = r by
      dsimp [R]
      exact strongLowerRadius_sub_delta r] at hsep
    rw [normalized_scale_cancel (by omega) hr0.le] at hsep
    simpa using hsep
  have hprod : (Z.card : ℝ≥0∞) * B ≤
      (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) * B := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZcard) bot_le
  have hmin : min 1 ((Z.card : ℝ≥0∞) * B) ≤
      min 1 ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) * B) :=
    min_le_min_left 1 hprod
  exact (mul_le_mul_of_nonneg_left (tsub_le_tsub_left hmin 1) bot_le).trans
    (by simpa [B, R, a] using hsep')

/-- Pointwise normalized corrected-path separation at positive depth. -/
theorem determinantCorrected_strongLowerWitness_le_wasserstein_one_pointwise
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ENNReal.ofReal r *
        (1 - min 1
          ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
            haarSmallBallBound (d + 1)
              (strongLowerRadius r) (strongLowerCap r))) ≤
      normalizedWasserstein 1 (d + 1)
        (determinantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedProcessSupport_cover d hd hm
      (strongLowerDelta_pos hr) A x
  apply specialOrthogonal_strongLowerWitness_le_wasserstein_one_of_cover
    d m hd (determinantCorrectedProcessLaw d m hd A x)
    (determinantCorrectedProcessSupport d m hd A x)
    (measurableSet_determinantCorrectedProcessSupport d m hd A x)
    (determinantCorrectedProcessLaw_processSupport_eq_one d m hd A x)
    Z hr0 hr
  · simpa [strongLowerCoverCard] using hZcard
  · exact hZS
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hz
    exact determinantCorrection_det d hd U
  · exact hnet

/-- Quantitative normalized obstruction for the determinant-corrected path
sampler, uniform over every positive depth through `c n / log n`. -/
theorem exists_eventually_determinantCorrected_normalized_lower_at_n_div_log_n
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (m : ℕ), 0 < m → (m : ℝ) ≤ cDepth *
            (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) →
          ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
            (x : OrthogonalMatrix (d + 1)),
            ENNReal.ofReal eps <
              normalizedWasserstein 2 (d + 1)
                (determinantCorrectedProcessLawAllDimensions d m A x)
                (specialOrthogonalHaarAmbientAllDimensions d) := by
  let r : ℝ := (eps + Real.sqrt 2) / 2
  have her : eps < r := by dsimp [r]; linarith
  have hr0 : 0 < r := heps.trans her
  have hr : r < Real.sqrt 2 := by dsimp [r]; linarith
  let q : ℝ := (r - eps) / (2 * r)
  have hq0 : 0 < q := by dsimp [q]; positivity
  obtain ⟨c, hc, hball⟩ := exists_haarSmallBallBound_le_exp_neg_sq
    (strongLowerRadius_pos hr0) (strongLowerRadius_lt_sqrt_two hr)
    (strongLowerCap_pos hr0 hr) (strongLowerCap_lt_traceThreshold hr0 hr)
  refine ⟨c / 12, by positivity, ?_⟩
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hball' : ∀ᶠ d : ℕ in atTop,
      haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
        ENNReal.ofReal (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2))) :=
    (tendsto_add_atTop_nat 1).eventually hball
  let K : ℕ := Nat.ceil (Real.pi * Real.sqrt 2 / strongLowerDelta r) + 1
  have hgrid : ∀ᶠ d : ℕ in atTop, K ≤ d + 1 :=
    eventually_atTop.2 ⟨K, fun d hd ↦ by omega⟩
  have hlog : ∀ᶠ d : ℕ in atTop,
      c / 12 ≤ Real.log (((d + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  have hNsq : Tendsto (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) ^ 2))
      atTop atTop := by
    simpa only [pow_two] using hN.atTop_mul_atTop₀ hN
  have hexponent : Tendsto
      (fun d : ℕ ↦ -(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))
      atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hNsq
    have hscaled := hneg.const_mul_atBot
      (show 0 < 3 * c / 4 by positivity)
    simpa only [Function.comp_apply, mul_neg, neg_mul] using hscaled
  have hupper : Tendsto
      (fun d : ℕ ↦ ENNReal.ofReal
        (Real.exp (-(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hexponent)
  have hsmall := hupper.eventually_lt_const (ENNReal.ofReal_pos.mpr hq0)
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hball', hgrid, hlog, hsmall, hdpos] with
    d hbd hgd hld hsd hdp
  intro m hm hmd A x
  rw [determinantCorrectedProcessLawAllDimensions_eq d m hdp,
    specialOrthogonalHaarAmbientAllDimensions_eq d hdp]
  have hprod := strongLower_cover_mul_smallBall_le_uniformExponential
    hr hc hld hmd (by simpa [K] using hgd) hbd
  have herr :
      (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
          haarSmallBallBound (d + 1)
            (strongLowerRadius r) (strongLowerCap r) <
        ENNReal.ofReal q := hprod.trans_lt (by simpa using hsd)
  have hwitness :=
    ofReal_lt_strongLowerWitness_of_error_lt heps.le her herr
  exact hwitness.trans_le <|
    (determinantCorrected_strongLowerWitness_le_wasserstein_one_pointwise
      d m hdp hm A x hr0 hr).trans
      (normalizedWasserstein_one_le_two _ _)

/-- Shrinking-radius absolute separation from conditional Haar, abstracted
over a determinant-one support net. -/
theorem specialOrthogonal_absoluteLowerPointwise_of_cover
    {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps)
    (hc : AbsoluteLowerConditions (d + 1) eps)
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1)))
    (S : Set (OrthogonalMatrix (d + 1)))
    (hSmeas : MeasurableSet S) (hmuS : (mu : Measure _) S = 1)
    (Z : Finset (OrthogonalMatrix (d + 1)))
    (hZcard : Z.card ≤ absoluteCoverCard (d + 1) m eps)
    (hZdet : ∀ z ∈ Z, z.1.det = 1)
    (hnet : ∀ y ∈ S, ∃ z ∈ Z,
      normalizedDistance y z ≤ absoluteDelta (d + 1) eps) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1) mu
        (specialOrthogonalHaarAmbient d hd) := by
  let B := haarSmallBallBound (d + 1)
    (absoluteRadius (d + 1) eps) (absoluteCap (d + 1) eps)
  have hball : ∀ z ∈ Z,
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (absoluteRadius (d + 1) eps)) ≤ B := by
    intro z hz
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d hd z (hZdet z hz)
      (absoluteRadius_pos (by omega) heps)
      (absoluteRadius_lt_sqrt_two (by omega) heps hc.ball_scale)
      (absoluteCap_pos (by omega) hc.ball_scale)
      (absoluteCap_lt_traceThreshold (by omega) heps)
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (absoluteCoverCard (d + 1) m eps : ℝ≥0∞) := by
    exact_mod_cast hZcard
  have hcoverProduct := absolute_cover_mul_smallBall_le_exp
    hc.four_le hm hdepth heps hc.ball_scale hc.grid_scale hc.one_le_log
      hc.linear_absorbs_two hc.fixed_term_absorbed
  have hactual : (Z.card : ℝ≥0∞) * B < 1 / 2 := by
    calc
      (Z.card : ℝ≥0∞) * B ≤
          (absoluteCoverCard (d + 1) m eps : ℝ≥0∞) * B :=
        mul_le_mul_of_nonneg_right hcardENN bot_le
      _ ≤ ENNReal.ofReal
          (Real.exp (-(1 / 100 : ℝ) * ((d + 1 : ℕ) : ℝ) ^ 2 *
            Real.log ((d + 1 : ℕ) : ℝ))) := by
        simpa [B] using hcoverProduct
      _ < 1 / 2 := hc.exponential_lt_half
  have hactualOne : (Z.card : ℝ≥0∞) * B ≤ 1 :=
    hactual.le.trans (by norm_num)
  have hremain : (1 / 2 : ℝ≥0∞) <
      1 - min 1 ((Z.card : ℝ≥0∞) * B) := by
    rw [min_eq_right hactualOne]
    have hnot : ¬ (1 - (Z.card : ℝ≥0∞) * B ≤
        1 - (1 / 2 : ℝ≥0∞)) := by
      rw [ENNReal.sub_le_sub_iff_left (by norm_num) (by simp)]
      exact not_le_of_gt hactual
    have hstrict : 1 - (1 / 2 : ℝ≥0∞) <
        1 - (Z.card : ℝ≥0∞) * B := lt_of_not_ge hnot
    norm_num at hstrict
    simpa only [one_div] using hstrict
  have hsep := normalizedFiniteNetSeparationWasserstein
    (n := d + 1) (by omega) (source := mu)
    (target := specialOrthogonalHaarAmbient d hd) Z
    hSmeas hmuS (absoluteDelta_pos (by omega) heps).le
    (absoluteDelta_lt_radius (by omega) heps)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal (2 * eps) *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
      frobeniusWasserstein 1 (d + 1) mu
        (specialOrthogonalHaarAmbient d hd) := by
    rw [absoluteRadius_sub_delta_mul_sqrt
      (n := d + 1) (by omega) eps] at hsep
    simpa [frobeniusWasserstein] using hsep
  have hscale : ENNReal.ofReal eps =
      ENNReal.ofReal (2 * eps) * (1 / 2 : ℝ≥0∞) := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * eps)]
    congr 1
    ring
  rw [hscale]
  exact (ENNReal.mul_lt_mul_right (by positivity) ENNReal.ofReal_ne_top
    hremain).trans_le hsep'

/-- Pointwise absolute `W₁` obstruction for the corrected path sampler. -/
theorem determinantCorrected_absoluteLowerPointwise
    {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps)
    (hc : AbsoluteLowerConditions (d + 1) eps)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1)
        (determinantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedProcessSupport_cover d hd hm
      (absoluteDelta_pos (n := d + 1) (by omega) heps) A x
  apply specialOrthogonal_absoluteLowerPointwise_of_cover hd hm hdepth heps hc
    (determinantCorrectedProcessLaw d m hd A x)
    (determinantCorrectedProcessSupport d m hd A x)
    (measurableSet_determinantCorrectedProcessSupport d m hd A x)
    (determinantCorrectedProcessLaw_processSupport_eq_one d m hd A x) Z
  · simpa [absoluteCoverCard] using hZcard
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hZS z hz
    exact determinantCorrection_det d hd U
  · exact hnet

/-- More precise eventual Frobenius-`W₁` obstruction from the manuscript,
uniform over corrected path schedules. -/
theorem eventually_determinantCorrected_absoluteLower_wasserstein_one
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 1 (d + 1)
            (determinantCorrectedProcessLawAllDimensions d m A x)
            (specialOrthogonalHaarAmbientAllDimensions d) := by
  have hconditions : ∀ᶠ d : ℕ in atTop,
      AbsoluteLowerConditions (d + 1) eps :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_absoluteLowerConditions eps)
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hconditions, hdpos] with d hc hd
  intro m hm hdepth A x
  rw [determinantCorrectedProcessLawAllDimensions_eq d m hd,
    specialOrthogonalHaarAmbientAllDimensions_eq d hd]
  exact determinantCorrected_absoluteLowerPointwise
    hd hm hdepth heps hc A x

theorem eventually_determinantCorrected_absoluteLower_wasserstein_two
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 2 (d + 1)
            (determinantCorrectedProcessLawAllDimensions d m A x)
            (specialOrthogonalHaarAmbientAllDimensions d) := by
  filter_upwards
      [eventually_determinantCorrected_absoluteLower_wasserstein_one heps]
    with d hd
  intro m hm hdepth A x
  exact (hd m hm hdepth A x).trans_le
    (frobeniusWasserstein_one_le_two _ _)

/-! ## Corrected mixing-time lower bounds -/

theorem exists_eventually_determinantCorrectedNormalizedSweepMixingTime_lower
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
          (∃ m, DeterminantCorrectedNormalizedSweepAccurate d hd A
            (ENNReal.ofReal eps) m) →
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
            (determinantCorrectedNormalizedSweepMixingTime d hd A
              (ENNReal.ofReal eps) : ℝ) := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_determinantCorrected_normalized_lower_at_n_div_log_n
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  filter_upwards [hlower] with d hld
  intro hd A hhit
  let t := determinantCorrectedNormalizedSweepMixingTime d hd A
    (ENNReal.ofReal eps)
  have htAcc : DeterminantCorrectedNormalizedSweepAccurate d hd A
      (ENNReal.ofReal eps) t :=
    determinantCorrectedNormalizedSweepMixingTime_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : DeterminantCorrectedNormalizedSweepAccurate d hd A
        (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedProcessLaw d 0 hd (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [determinantCorrectedProcessLaw_zero_normalizedWasserstein_two]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 (by norm_num))).2
        hepslt
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hfar := hld t htpos ht.le (insertionPrefix A t) (1 :
      OrthogonalMatrix (d + 1))
    rw [determinantCorrectedProcessLawAllDimensions_eq d t hd,
      specialOrthogonalHaarAmbientAllDimensions_eq d hd] at hfar
    exact (not_lt_of_ge (htAcc 1)) hfar

theorem eventually_determinantCorrectedFrobeniusSweepMixingTime_lower_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
        (∃ m, DeterminantCorrectedFrobeniusSweepAccurate d hd A
          (ENNReal.ofReal eps) m) →
        ((d + 1 : ℕ) : ℝ) / 100 ≤
          (determinantCorrectedFrobeniusSweepMixingTime d hd A
            (ENNReal.ofReal eps) : ℝ) := by
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsqrt : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hscale : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ)) * Real.sqrt 2)
      atTop atTop :=
    hsqrt.atTop_mul_const (Real.sqrt_pos.2 (by norm_num))
  have hzero := hscale.eventually_gt_atTop eps
  filter_upwards
      [eventually_determinantCorrected_absoluteLower_wasserstein_two heps,
        hzero] with d hlower hzero
  intro hd A hhit
  let t := determinantCorrectedFrobeniusSweepMixingTime d hd A
    (ENNReal.ofReal eps)
  have htAcc : DeterminantCorrectedFrobeniusSweepAccurate d hd A
      (ENNReal.ofReal eps) t := firstNatSatisfying_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : DeterminantCorrectedFrobeniusSweepAccurate d hd A
        (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        frobeniusWasserstein 2 (d + 1)
          (determinantCorrectedProcessLaw d 0 hd (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [determinantCorrectedProcessLaw_zero_frobeniusWasserstein_two]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hzero
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hdepth : 100 * t ≤ d + 1 := by
      have htR : (t : ℝ) < ((d + 1 : ℕ) : ℝ) / 100 := ht
      have hcast : ((100 * t : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
        push_cast
        have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)).1 htR
        simpa [mul_comm] using h
      exact_mod_cast hcast.le
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar := hlower t htpos hdepth (insertionPrefix A t) x
    rw [determinantCorrectedProcessLawAllDimensions_eq d t hd,
      specialOrthogonalHaarAmbientAllDimensions_eq d hd] at hfar
    exact (not_lt_of_ge (htAcc x)) hfar

/-! ## Unconditional numerical upper thresholds -/

theorem determinantCorrectedNormalizedSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    DeterminantCorrectedNormalizedSweepAccurate d (by omega) A
      (ENNReal.ofReal eps) (normalizedSweepUpperCount d eps) := by
  intro x
  exact (determinantCorrected_normalized_exponential_bound_unconditional d
    (normalizedSweepUpperCount d eps) hd
    (normalizedSweepUpperCount_pos d heps hepslt)
    (insertionPrefix A (normalizedSweepUpperCount d eps)) x).trans
      (ENNReal.ofReal_le_ofReal
        (normalized_exponential_at_upperCount_le d heps))

theorem determinantCorrectedNormalizedSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    determinantCorrectedNormalizedSweepMixingTime d (by omega) A
        (ENNReal.ofReal eps) ≤ normalizedSweepUpperCount d eps :=
  determinantCorrectedNormalizedSweepMixingTime_le
    (determinantCorrectedNormalizedSweepAccurate_upperCount
      d hd heps hepslt A)

theorem determinantCorrectedFrobeniusSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    DeterminantCorrectedFrobeniusSweepAccurate d (by omega) A
      (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
  by_cases hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)
  · intro x
    exact (determinantCorrected_frobenius_exponential_bound_unconditional d
      (frobeniusSweepUpperCount d eps) hd
      (frobeniusSweepUpperCount_pos_of_lt d heps hepslt)
      (insertionPrefix A (frobeniusSweepUpperCount d eps)) x).trans
        (ENNReal.ofReal_le_ofReal
          (frobenius_exponential_at_upperCount_le_of_lt d heps))
  · have hepsge : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ eps :=
      le_of_not_gt hepslt
    have hcount : frobeniusSweepUpperCount d eps = 0 := by
      rw [frobeniusSweepUpperCount, Nat.ceil_eq_zero]
      have hratio : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) / eps ≤ 1 :=
        (div_le_one heps).2 hepsge
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity) hratio)
    rw [hcount]
    intro x
    rw [determinantCorrectedProcessLaw_zero_frobeniusWasserstein_two]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt 2 ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left sqrt_two_lt_pi.le (Real.sqrt_nonneg _)
      _ = Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ eps := hepsge

theorem determinantCorrectedFrobeniusSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    determinantCorrectedFrobeniusSweepMixingTime d (by omega) A
        (ENNReal.ofReal eps) ≤ frobeniusSweepUpperCount d eps :=
  determinantCorrectedFrobeniusSweepMixingTime_le
    (determinantCorrectedFrobeniusSweepAccurate_upperCount d hd heps A)

/-! ## The two determinant-corrected mixing-time corollaries -/

theorem determinantCorrectedNormalizedSweepMixingTime_gap
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd1 : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
              (determinantCorrectedNormalizedSweepMixingTime d hd1 A
                (ENNReal.ofReal eps) : ℝ) ∧
            determinantCorrectedNormalizedSweepMixingTime d hd1 A
                (ENNReal.ofReal eps) ≤ normalizedSweepUpperCount d eps := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_determinantCorrectedNormalizedSweepMixingTime_lower
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [hlower, hdlarge] with d hld hd
  intro hd1 A
  have hacc := determinantCorrectedNormalizedSweepAccurate_upperCount
    d hd heps hepslt A
  have hacc' : DeterminantCorrectedNormalizedSweepAccurate d hd1 A
      (ENNReal.ofReal eps) (normalizedSweepUpperCount d eps) := by
    simpa only using hacc
  exact ⟨hld hd1 A ⟨normalizedSweepUpperCount d eps, hacc'⟩,
    determinantCorrectedNormalizedSweepMixingTime_le hacc'⟩

theorem determinantCorrectedFrobeniusSweepMixingTime_gap_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd1 : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
        ((d + 1 : ℕ) : ℝ) / 100 ≤
            (determinantCorrectedFrobeniusSweepMixingTime d hd1 A
              (ENNReal.ofReal eps) : ℝ) ∧
          determinantCorrectedFrobeniusSweepMixingTime d hd1 A
              (ENNReal.ofReal eps) ≤ frobeniusSweepUpperCount d eps := by
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards
      [eventually_determinantCorrectedFrobeniusSweepMixingTime_lower_oneHundred
        heps, hdlarge] with d hld hd
  intro hd1 A
  have hacc := determinantCorrectedFrobeniusSweepAccurate_upperCount
    d hd heps A
  have hacc' : DeterminantCorrectedFrobeniusSweepAccurate d hd1 A
      (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
    simpa only using hacc
  exact ⟨hld hd1 A ⟨frobeniusSweepUpperCount d eps, hacc'⟩,
    determinantCorrectedFrobeniusSweepMixingTime_le hacc'⟩

end

end RotationMixing

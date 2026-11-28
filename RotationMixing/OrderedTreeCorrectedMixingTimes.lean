import RotationMixing.DeterminantCorrectedMixingTimes
import RotationMixing.OrderedTreeMixingTimes
import RotationMixing.OrderedTreeExtensions

/-!
# Mixing times for determinant-corrected varying ordered-tree sweeps

This is the combined extension asserted after the ordered-tree proposition:
the deterministic tree may change at every sweep, and the resulting sampler
is pushed into `SO(d+1)` by determinant correction.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Accuracy predicates, hitting times, and metric scaling -/

def DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    normalizedWasserstein 2 (d + 1)
      (determinantCorrectedOrderedTreeProcessLaw d m hd
        (orderedTreePrefix T m) (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

def DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    frobeniusWasserstein 2 (d + 1)
      (determinantCorrectedOrderedTreeProcessLaw d m hd
        (orderedTreePrefix T m) (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

noncomputable def determinantCorrectedOrderedTreeNormalizedSweepMixingTime
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying
    (DeterminantCorrectedOrderedTreeNormalizedSweepAccurate d hd T A eps)

noncomputable def determinantCorrectedOrderedTreeFrobeniusSweepMixingTime
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying
    (DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate d hd T A eps)

theorem determinantCorrectedOrderedTreeNormalizedSweepMixingTime_spec
    {d : ℕ} {hd : 1 ≤ d} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    (h : ∃ m, DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd T A eps m) :
    DeterminantCorrectedOrderedTreeNormalizedSweepAccurate d hd T A eps
      (determinantCorrectedOrderedTreeNormalizedSweepMixingTime
        d hd T A eps) :=
  firstNatSatisfying_spec h

theorem determinantCorrectedOrderedTreeNormalizedSweepMixingTime_le
    {d : ℕ} {hd : 1 ≤ d} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd T A eps m) :
    determinantCorrectedOrderedTreeNormalizedSweepMixingTime d hd T A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_le
    {d : ℕ} {hd : 1 ≤ d} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
      d hd T A eps m) :
    determinantCorrectedOrderedTreeFrobeniusSweepMixingTime d hd T A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem determinantCorrectedOrderedTreeFrobeniusSweepAccurate_iff_normalized
    {d m : ℕ} (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate d hd T A eps m ↔
      DeterminantCorrectedOrderedTreeNormalizedSweepAccurate d hd T A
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

theorem determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_eq_normalized_div
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    determinantCorrectedOrderedTreeFrobeniusSweepMixingTime d hd T A eps =
      determinantCorrectedOrderedTreeNormalizedSweepMixingTime d hd T A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) := by
  apply firstNatSatisfying_congr
  exact fun m ↦
    determinantCorrectedOrderedTreeFrobeniusSweepAccurate_iff_normalized
      hd T A eps

theorem determinantCorrectedOrderedTreeNormalizedSweepMixingTime_eq_frobenius_mul
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    determinantCorrectedOrderedTreeNormalizedSweepMixingTime d hd T A eps =
      determinantCorrectedOrderedTreeFrobeniusSweepMixingTime d hd T A
        (ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps) := by
  rw [determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_eq_normalized_div]
  have hs0 : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ 0 := by positivity
  have hst : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ ∞ := by simp
  rw [show ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps =
    eps * ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) by ac_rfl]
  rw [ENNReal.mul_div_cancel_right hs0 hst]

/-! ## Zero time and pointwise lower bounds -/

@[simp] theorem determinantCorrectedOrderedTreeProcessLaw_zero_eq_diracProba
    (d : ℕ) (hd : 1 ≤ d) (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    determinantCorrectedOrderedTreeProcessLaw d 0 hd T A x =
      MeasureTheory.diracProba (determinantCorrection d hd (A 0 * x)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (determinantCorrection d hd)
      (orderedTreeProcessLaw d 0 T A x : Measure _) =
    Measure.dirac (determinantCorrection d hd (A 0 * x))
  rw [show (orderedTreeProcessLaw d 0 T A x : Measure _) =
      Measure.dirac (A 0 * x) by
    exact congrArg ProbabilityMeasure.toMeasure
      (orderedTreeProcessLaw_zero_eq_diracProba d T A x)]
  exact Measure.map_dirac' (measurable_determinantCorrection d hd) (A 0 * x)

theorem determinantCorrectedOrderedTreeProcessLaw_zero_normalizedWasserstein_two
    {d : ℕ} (hd : 1 ≤ d) (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw d 0 hd T A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [determinantCorrectedOrderedTreeProcessLaw_zero_eq_diracProba,
    normalizedWasserstein, frobeniusWasserstein,
    wasserstein_diracProba_specialOrthogonalHaarAmbient_two]
  exact independent_normalized_cost_eq_sqrt_two (by omega)

theorem determinantCorrectedOrderedTreeProcessLaw_zero_frobeniusWasserstein_two
    {d : ℕ} (hd : 1 ≤ d) (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw d 0 hd T A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega),
    determinantCorrectedOrderedTreeProcessLaw_zero_normalizedWasserstein_two]

theorem determinantCorrectedOrderedTree_strongLowerWitness_pointwise
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ENNReal.ofReal r *
        (1 - min 1
          ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
            haarSmallBallBound (d + 1)
              (strongLowerRadius r) (strongLowerCap r))) ≤
      normalizedWasserstein 1 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedOrderedTreeProcessSupport_cover hd hm
      (strongLowerDelta_pos hr) T A x
  apply specialOrthogonal_strongLowerWitness_le_wasserstein_one_of_cover
    d m hd (determinantCorrectedOrderedTreeProcessLaw d m hd T A x)
    (determinantCorrectedOrderedTreeProcessSupport d m hd T A x)
    (measurableSet_determinantCorrectedOrderedTreeProcessSupport d m hd T A x)
    (determinantCorrectedOrderedTreeProcessLaw_support_eq_one d m hd T A x)
    Z hr0 hr
  · simpa [strongLowerCoverCard] using hZcard
  · exact hZS
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hz
    exact determinantCorrection_det d hd U
  · exact hnet

theorem determinantCorrectedOrderedTree_absoluteLowerPointwise
    {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps)
    (hc : AbsoluteLowerConditions (d + 1) eps)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedOrderedTreeProcessSupport_cover hd hm
      (absoluteDelta_pos (n := d + 1) (by omega) heps) T A x
  apply specialOrthogonal_absoluteLowerPointwise_of_cover hd hm hdepth heps hc
    (determinantCorrectedOrderedTreeProcessLaw d m hd T A x)
    (determinantCorrectedOrderedTreeProcessSupport d m hd T A x)
    (measurableSet_determinantCorrectedOrderedTreeProcessSupport d m hd T A x)
    (determinantCorrectedOrderedTreeProcessLaw_support_eq_one d m hd T A x) Z
  · simpa [absoluteCoverCard] using hZcard
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hZS z hz
    exact determinantCorrection_det d hd U
  · exact hnet

/-! ## Uniform lower bounds -/

theorem exists_eventually_determinantCorrectedOrderedTree_normalized_lower_at_n_div_log_n
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (m : ℕ), 0 < m → (m : ℝ) ≤ cDepth *
            (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) →
          ∀ (T : Fin m → OrderedRootedTree d)
            (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
            (x : OrthogonalMatrix (d + 1)),
            ENNReal.ofReal eps <
              normalizedWasserstein 2 (d + 1)
                (determinantCorrectedOrderedTreeProcessLawAllDimensions
                  d m T A x)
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
  intro m hm hmd T A x
  rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq d m hdp,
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
    (determinantCorrectedOrderedTree_strongLowerWitness_pointwise
      d m hdp hm T A x hr0 hr).trans
      (normalizedWasserstein_one_le_two _ _)

/-- The manuscript's more precise absolute Frobenius-`W₁` obstruction for
the combined extension. -/
theorem eventually_determinantCorrectedOrderedTree_absoluteLower_wasserstein_one
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (T : Fin m → OrderedRootedTree d)
        (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 1 (d + 1)
            (determinantCorrectedOrderedTreeProcessLawAllDimensions
              d m T A x)
            (specialOrthogonalHaarAmbientAllDimensions d) := by
  have hconditions : ∀ᶠ d : ℕ in atTop,
      AbsoluteLowerConditions (d + 1) eps :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_absoluteLowerConditions eps)
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hconditions, hdpos] with d hc hd
  intro m hm hdepth T A x
  rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq d m hd,
    specialOrthogonalHaarAmbientAllDimensions_eq d hd]
  exact determinantCorrectedOrderedTree_absoluteLowerPointwise
    hd hm hdepth heps hc T A x

theorem eventually_determinantCorrectedOrderedTree_absoluteLower_wasserstein_two
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (T : Fin m → OrderedRootedTree d)
        (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 2 (d + 1)
            (determinantCorrectedOrderedTreeProcessLawAllDimensions
              d m T A x)
            (specialOrthogonalHaarAmbientAllDimensions d) := by
  filter_upwards
      [eventually_determinantCorrectedOrderedTree_absoluteLower_wasserstein_one
        heps] with d hd
  intro m hm hdepth T A x
  exact (hd m hm hdepth T A x).trans_le
    (frobeniusWasserstein_one_le_two _ _)

/-! ## Corrected varying-tree mixing-time lower bounds -/

/-- The retained-volume obstruction converted into a lower bound on the
first normalized-accuracy hitting time, uniformly over the infinite tree and
insertion schedules. -/
theorem
    exists_eventually_determinantCorrectedOrderedTreeNormalizedSweepMixingTime_lower
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
          (A : ℕ → OrthogonalMatrix (d + 1)),
          (∃ m, DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
            d hd T A (ENNReal.ofReal eps) m) →
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
            (determinantCorrectedOrderedTreeNormalizedSweepMixingTime
              d hd T A (ENNReal.ofReal eps) : ℝ) := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_determinantCorrectedOrderedTree_normalized_lower_at_n_div_log_n
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  filter_upwards [hlower] with d hld
  intro hd T A hhit
  let t := determinantCorrectedOrderedTreeNormalizedSweepMixingTime
    d hd T A (ENNReal.ofReal eps)
  have htAcc : DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd T A (ENNReal.ofReal eps) t :=
    determinantCorrectedOrderedTreeNormalizedSweepMixingTime_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
        d hd T A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedOrderedTreeProcessLaw d 0 hd
            (orderedTreePrefix T 0) (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [determinantCorrectedOrderedTreeProcessLaw_zero_normalizedWasserstein_two]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (Real.sqrt_pos.2 (by norm_num))).2 hepslt
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hfar := hld t htpos ht.le (orderedTreePrefix T t)
      (insertionPrefix A t) (1 : OrthogonalMatrix (d + 1))
    rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq d t hd,
      specialOrthogonalHaarAmbientAllDimensions_eq d hd] at hfar
    exact (not_lt_of_ge (htAcc 1)) hfar

/-- Fixed absolute accuracy requires at least `(d+1)/100` corrected
varying-tree sweeps, eventually. -/
theorem
    eventually_determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_lower_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
        (A : ℕ → OrthogonalMatrix (d + 1)),
        (∃ m, DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
          d hd T A (ENNReal.ofReal eps) m) →
        ((d + 1 : ℕ) : ℝ) / 100 ≤
          (determinantCorrectedOrderedTreeFrobeniusSweepMixingTime
            d hd T A (ENNReal.ofReal eps) : ℝ) := by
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
      [eventually_determinantCorrectedOrderedTree_absoluteLower_wasserstein_two
        heps, hzero] with d hlower hzero
  intro hd T A hhit
  let t := determinantCorrectedOrderedTreeFrobeniusSweepMixingTime
    d hd T A (ENNReal.ofReal eps)
  have htAcc : DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
      d hd T A (ENNReal.ofReal eps) t := firstNatSatisfying_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
        d hd T A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        frobeniusWasserstein 2 (d + 1)
          (determinantCorrectedOrderedTreeProcessLaw d 0 hd
            (orderedTreePrefix T 0) (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [determinantCorrectedOrderedTreeProcessLaw_zero_frobeniusWasserstein_two]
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
    have hfar := hlower t htpos hdepth (orderedTreePrefix T t)
      (insertionPrefix A t) x
    rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq d t hd,
      specialOrthogonalHaarAmbientAllDimensions_eq d hd] at hfar
    exact (not_lt_of_ge (htAcc x)) hfar

/-! ## Unconditional numerical upper thresholds -/

theorem determinantCorrectedOrderedTreeNormalizedSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    DeterminantCorrectedOrderedTreeNormalizedSweepAccurate d (by omega)
      T A (ENNReal.ofReal eps) (normalizedSweepUpperCount d eps) := by
  intro x
  exact
    (determinantCorrectedOrderedTree_normalized_exponential_bound_unconditional
      d (normalizedSweepUpperCount d eps) hd
      (normalizedSweepUpperCount_pos d heps hepslt)
      (orderedTreePrefix T (normalizedSweepUpperCount d eps))
      (insertionPrefix A (normalizedSweepUpperCount d eps)) x).trans
        (ENNReal.ofReal_le_ofReal
          (normalized_exponential_at_upperCount_le d heps))

theorem determinantCorrectedOrderedTreeNormalizedSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    determinantCorrectedOrderedTreeNormalizedSweepMixingTime d (by omega)
        T A (ENNReal.ofReal eps) ≤ normalizedSweepUpperCount d eps :=
  determinantCorrectedOrderedTreeNormalizedSweepMixingTime_le
    (determinantCorrectedOrderedTreeNormalizedSweepAccurate_upperCount
      d hd heps hepslt T A)

theorem determinantCorrectedOrderedTreeFrobeniusSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate d (by omega)
      T A (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
  by_cases hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)
  · intro x
    exact
      (determinantCorrectedOrderedTree_frobenius_exponential_bound_unconditional
        d (frobeniusSweepUpperCount d eps) hd
        (frobeniusSweepUpperCount_pos_of_lt d heps hepslt)
        (orderedTreePrefix T (frobeniusSweepUpperCount d eps))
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
    rw [determinantCorrectedOrderedTreeProcessLaw_zero_frobeniusWasserstein_two]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt 2 ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left sqrt_two_lt_pi.le (Real.sqrt_nonneg _)
      _ = Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ eps := hepsge

theorem determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    determinantCorrectedOrderedTreeFrobeniusSweepMixingTime d (by omega)
        T A (ENNReal.ofReal eps) ≤ frobeniusSweepUpperCount d eps :=
  determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_le
    (determinantCorrectedOrderedTreeFrobeniusSweepAccurate_upperCount
      d hd heps T A)

/-! ## The two corrected varying-tree mixing-time corollaries -/

/-- The fixed-normalized-accuracy logarithmic gap, simultaneously for every
deterministic varying-tree and insertion schedule. -/
theorem determinantCorrectedOrderedTreeNormalizedSweepMixingTime_gap
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd1 : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
          (A : ℕ → OrthogonalMatrix (d + 1)),
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
              (determinantCorrectedOrderedTreeNormalizedSweepMixingTime
                d hd1 T A (ENNReal.ofReal eps) : ℝ) ∧
            determinantCorrectedOrderedTreeNormalizedSweepMixingTime
                d hd1 T A (ENNReal.ofReal eps) ≤
              normalizedSweepUpperCount d eps := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_determinantCorrectedOrderedTreeNormalizedSweepMixingTime_lower
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [hlower, hdlarge] with d hld hd
  intro hd1 T A
  have hacc :=
    determinantCorrectedOrderedTreeNormalizedSweepAccurate_upperCount
      d hd heps hepslt T A
  have hacc' : DeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd1 T A (ENNReal.ofReal eps) (normalizedSweepUpperCount d eps) := by
    simpa only using hacc
  exact ⟨hld hd1 T A ⟨normalizedSweepUpperCount d eps, hacc'⟩,
    determinantCorrectedOrderedTreeNormalizedSweepMixingTime_le hacc'⟩

/-- The fixed-absolute-accuracy logarithmic gap with the manuscript's
universal lower constant `c_* = 1/100`. -/
theorem determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_gap_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd1 : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
        (A : ℕ → OrthogonalMatrix (d + 1)),
        ((d + 1 : ℕ) : ℝ) / 100 ≤
            (determinantCorrectedOrderedTreeFrobeniusSweepMixingTime
              d hd1 T A (ENNReal.ofReal eps) : ℝ) ∧
          determinantCorrectedOrderedTreeFrobeniusSweepMixingTime
              d hd1 T A (ENNReal.ofReal eps) ≤
            frobeniusSweepUpperCount d eps := by
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards
      [eventually_determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_lower_oneHundred
        heps, hdlarge] with d hld hd
  intro hd1 T A
  have hacc :=
    determinantCorrectedOrderedTreeFrobeniusSweepAccurate_upperCount
      d hd heps T A
  have hacc' : DeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
      d hd1 T A (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
    simpa only using hacc
  exact ⟨hld hd1 T A ⟨frobeniusSweepUpperCount d eps, hacc'⟩,
    determinantCorrectedOrderedTreeFrobeniusSweepMixingTime_le hacc'⟩

end

end RotationMixing

import RotationMixing.MixingTimes
import RotationMixing.OrderedTreeResults
import RotationMixing.OrderedTreeUpper
import RotationMixing.OrderedTreeLocal

/-!
# Mixing times for varying ordered-tree sweeps

This file formalizes the two mixing-time corollaries following the ordered-tree
proposition in the manuscript.  Both the ordered rooted tree and the
deterministic insertion may vary from one sweep to the next; a single infinite
schedule is restricted to the prefix used at the proposed hitting time.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Infinite schedules and hitting times -/

/-- Restrict an infinite ordered-tree schedule to the first `m` sweeps. -/
def orderedTreePrefix {d : ℕ} (T : ℕ → OrderedRootedTree d) (m : ℕ) :
    Fin m → OrderedRootedTree d :=
  fun t ↦ T t

/-- Worst-start normalized `W₂` accuracy after `m` varying tree sweeps. -/
def OrderedTreeNormalizedSweepAccurate (d : ℕ)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    normalizedWasserstein 2 (d + 1)
      (orderedTreeProcessLaw d m (orderedTreePrefix T m)
        (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1))) ≤ eps

/-- Worst-start unnormalized Frobenius `W₂` accuracy after `m` varying
tree sweeps. -/
def OrderedTreeFrobeniusSweepAccurate (d : ℕ)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    frobeniusWasserstein 2 (d + 1)
      (orderedTreeProcessLaw d m (orderedTreePrefix T m)
        (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1))) ≤ eps

/-- First normalized-accuracy hitting time for an infinite varying-tree
schedule. -/
noncomputable def orderedTreeNormalizedSweepMixingTime (d : ℕ)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying (OrderedTreeNormalizedSweepAccurate d T A eps)

/-- First absolute/Frobenius-accuracy hitting time for an infinite varying-tree
schedule. -/
noncomputable def orderedTreeFrobeniusSweepMixingTime (d : ℕ)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying (OrderedTreeFrobeniusSweepAccurate d T A eps)

theorem orderedTreeNormalizedSweepMixingTime_spec {d : ℕ}
    {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    (h : ∃ m, OrderedTreeNormalizedSweepAccurate d T A eps m) :
    OrderedTreeNormalizedSweepAccurate d T A eps
      (orderedTreeNormalizedSweepMixingTime d T A eps) :=
  firstNatSatisfying_spec h

theorem orderedTreeNormalizedSweepMixingTime_le {d : ℕ}
    {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : OrderedTreeNormalizedSweepAccurate d T A eps m) :
    orderedTreeNormalizedSweepMixingTime d T A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem orderedTreeFrobeniusSweepMixingTime_le {d : ℕ}
    {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : OrderedTreeFrobeniusSweepAccurate d T A eps m) :
    orderedTreeFrobeniusSweepMixingTime d T A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

/-! ## Exact metric scaling -/

theorem orderedTreeFrobeniusSweepAccurate_iff_normalized {d m : ℕ}
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    OrderedTreeFrobeniusSweepAccurate d T A eps m ↔
      OrderedTreeNormalizedSweepAccurate d T A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) m := by
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))
  have hs0 : s ≠ 0 := by
    dsimp [s]
    positivity
  have hst : s ≠ ∞ := by simp [s]
  constructor
  · intro h x
    apply (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).2
    rw [mul_comm]
    rw [← frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega)]
    exact h x
  · intro h x
    rw [frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega)]
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).1 (h x)

theorem orderedTreeFrobeniusSweepMixingTime_eq_normalized_div (d : ℕ)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    orderedTreeFrobeniusSweepMixingTime d T A eps =
      orderedTreeNormalizedSweepMixingTime d T A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) := by
  apply firstNatSatisfying_congr
  exact fun m ↦ orderedTreeFrobeniusSweepAccurate_iff_normalized T A eps

/-! ## Time zero and unconditional numerical upper thresholds -/

@[simp] theorem orderedTreeProcessLaw_zero_eq_diracProba (d : ℕ)
    (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    orderedTreeProcessLaw d 0 T A x = MeasureTheory.diracProba (A 0 * x) := by
  calc
    orderedTreeProcessLaw d 0 T A x = processLaw d 0 A x := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [orderedTreeProcessLaw, processLaw,
        ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
      apply Measure.map_congr
      filter_upwards [] with omega
      rw [orderedTreeProcessOutput_zero, processOutput_zero]
    _ = MeasureTheory.diracProba (A 0 * x) :=
      processLaw_zero_eq_diracProba d A x

theorem orderedTreeProcessLaw_zero_normalizedWasserstein_two {d : ℕ}
    (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d 0 T A x)
      (haarProbability (OrthogonalMatrix (d + 1))) =
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [orderedTreeProcessLaw_zero_eq_diracProba, normalizedWasserstein,
    frobeniusWasserstein, wasserstein_diracProba_haar_two]
  exact independent_normalized_cost_eq_sqrt_two (by omega)

theorem orderedTreeProcessLaw_zero_frobeniusWasserstein_two {d : ℕ}
    (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d 0 T A x)
      (haarProbability (OrthogonalMatrix (d + 1))) =
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega),
    orderedTreeProcessLaw_zero_normalizedWasserstein_two]

/-! ## Uniform lower bounds -/

/-- The sharp varying-tree support cover, extended to the deterministic
zero-sweep output. -/
theorem exists_orderedTreeProcessSupport_cover_sharp_all
    (d m : ℕ) (hd : 0 < d) {delta : ℝ} (hdelta : 0 < delta)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ strongLowerCoverCard d m delta ∧
      (∀ z ∈ Z, z ∈ orderedTreeProcessSupport d m T A x) ∧
      ∀ y ∈ orderedTreeProcessSupport d m T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  by_cases hm : 0 < m
  · obtain ⟨Z, hcard, hZS, hnet⟩ :=
      exists_orderedTreeProcessSupport_cover_sharp hd hm hdelta T A x
    exact ⟨Z, by simpa [strongLowerCoverCard] using hcard, hZS, hnet⟩
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    let z : OrthogonalMatrix (d + 1) := A 0 * x
    refine ⟨{z}, ?_, ?_, ?_⟩
    · simp [strongLowerCoverCard]
    · intro y hy
      simp only [Finset.mem_singleton] at hy
      subst y
      exact ⟨default, by simp [z, orderedTreeProcessOutput_zero]⟩
    · intro y hy
      obtain ⟨omega, rfl⟩ := hy
      refine ⟨z, by simp, ?_⟩
      rw [orderedTreeProcessOutput_zero]
      simp [z, hdelta.le]

/-- Pointwise fixed-radius separation for a varying tree schedule, including
the deterministic output at `m = 0`. -/
theorem orderedTree_strongLowerWitness_le_wasserstein_one_pointwise
    (d m : ℕ) (hd : 0 < d)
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
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  let delta := strongLowerDelta r
  let R := strongLowerRadius r
  let a := strongLowerCap r
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_orderedTreeProcessSupport_cover_sharp_all d m hd
      (strongLowerDelta_pos hr) T A x
  have hR0 : 0 < R := strongLowerRadius_pos hr0
  have hRlt : R < Real.sqrt 2 := strongLowerRadius_lt_sqrt_two hr
  have ha0 : 0 < a := strongLowerCap_pos hr0 hr
  have haR : a < 1 - R ^ 2 / 2 :=
    strongLowerCap_lt_traceThreshold hr0 hr
  have ha1 : a < 1 := strongLowerCap_lt_one hr0 hr
  let B := haarSmallBallBound (d + 1) R a
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent z R) ≤ B := by
    intro z _hz
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound (by omega)
      hR0 hRlt ha0 haR
      (orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1) z
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := orderedTreeProcessLaw d m T A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_orderedTreeProcessSupport d m T A x)
    (orderedTreeProcessLaw_support_eq_one d m T A x)
    (strongLowerDelta_pos hr).le
    (show delta < R by
      dsimp [delta, R]
      rw [strongLowerRadius, add_comm]
      linarith)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1)
          (orderedTreeProcessLaw d m T A x)
          (haarProbability (OrthogonalMatrix (d + 1))) := by
    rw [show R - strongLowerDelta r = r by
      dsimp [R]
      exact strongLowerRadius_sub_delta r] at hsep
    rw [normalized_scale_cancel (by omega) hr0.le] at hsep
    simpa using hsep
  have hprod : (Z.card : ℝ≥0∞) * B ≤
      (strongLowerCoverCard d m delta : ℝ≥0∞) * B := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hZcard) bot_le
  have hmin : min 1 ((Z.card : ℝ≥0∞) * B) ≤
      min 1 ((strongLowerCoverCard d m delta : ℝ≥0∞) * B) :=
    min_le_min_left 1 hprod
  exact (mul_le_mul_of_nonneg_left (tsub_le_tsub_left hmin 1) bot_le).trans
    (by simpa [B, R, a, delta] using hsep')

/-- Quantitative fixed-normalized-accuracy obstruction, uniform over the
depth and over every varying ordered-tree schedule. -/
theorem exists_eventually_orderedTree_normalized_lower_at_n_div_log_n
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (m : ℕ), (m : ℝ) ≤ cDepth *
            (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) →
          ∀ (T : Fin m → OrderedRootedTree d)
            (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
            (x : OrthogonalMatrix (d + 1)),
            ENNReal.ofReal eps <
              normalizedWasserstein 2 (d + 1)
                (orderedTreeProcessLaw d m T A x)
                (haarProbability (OrthogonalMatrix (d + 1))) := by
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
  intro m hmd T A x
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
    (orderedTree_strongLowerWitness_le_wasserstein_one_pointwise
      d m hdp T A x hr0 hr).trans
      (normalizedWasserstein_one_le_two _ _)

/-- At a dimension satisfying the common absolute lower-bound conditions,
every positive varying-tree schedule of depth at most `(d+1)/100` is farther
than `eps` from Haar in Frobenius `W₁`. -/
theorem orderedTree_absoluteLowerPointwise
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps)
    (hc : AbsoluteLowerConditions (d + 1) eps)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1)
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_orderedTreeProcessSupport_cover_sharp hd hm
      (absoluteDelta_pos (n := d + 1) (by omega) heps) T A x
  have hcard : Z.card ≤ absoluteCoverCard (d + 1) m eps := by
    simpa [absoluteCoverCard] using hZcard
  let B := haarSmallBallBound (d + 1)
    (absoluteRadius (d + 1) eps) (absoluteCap (d + 1) eps)
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (absoluteRadius (d + 1) eps)) ≤ B := by
    intro z _hz
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound (by omega)
      (absoluteRadius_pos (by omega) heps)
      (absoluteRadius_lt_sqrt_two (by omega) heps hc.ball_scale)
      (absoluteCap_pos (by omega) hc.ball_scale)
      (absoluteCap_lt_traceThreshold (by omega) heps)
      (orthogonalHaar_hasOneStepHaarColumnCapBound
        (absoluteCap_pos (by omega) hc.ball_scale)
        (absoluteCap_lt_one (by omega) heps)) z
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (absoluteCoverCard (d + 1) m eps : ℝ≥0∞) := by
    exact_mod_cast hcard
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
    (n := d + 1) (by omega)
    (source := orderedTreeProcessLaw d m T A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_orderedTreeProcessSupport d m T A x)
    (orderedTreeProcessLaw_support_eq_one d m T A x)
    (absoluteDelta_pos (by omega) heps).le
    (absoluteDelta_lt_radius (by omega) heps)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal (2 * eps) *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
      frobeniusWasserstein 1 (d + 1)
        (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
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

/-- Uniform eventual absolute `W₁` obstruction for all varying ordered-tree
schedules. -/
theorem eventually_orderedTree_absoluteLower_wasserstein_one
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (T : Fin m → OrderedRootedTree d)
        (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 1 (d + 1)
            (orderedTreeProcessLaw d m T A x)
            (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hconditions : ∀ᶠ d : ℕ in atTop,
      AbsoluteLowerConditions (d + 1) eps :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_absoluteLowerConditions eps)
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hconditions, hdpos] with d hc hd
  intro m hm hdepth T A x
  exact orderedTree_absoluteLowerPointwise hd hm hdepth heps hc T A x

/-- Uniform eventual absolute `W₂` obstruction for all varying ordered-tree
schedules. -/
theorem eventually_orderedTree_absoluteLower_wasserstein_two
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (T : Fin m → OrderedRootedTree d)
        (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 2 (d + 1)
            (orderedTreeProcessLaw d m T A x)
            (haarProbability (OrthogonalMatrix (d + 1))) := by
  filter_upwards [eventually_orderedTree_absoluteLower_wasserstein_one heps]
    with d hd
  intro m hm hdepth T A x
  exact (hd m hm hdepth T A x).trans_le
    (frobeniusWasserstein_one_le_two _ _)

/-- The quantitative normalized obstruction converted to a lower bound for
the varying-tree first hitting time. -/
theorem exists_eventually_orderedTreeNormalizedSweepMixingTime_lower
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (T : ℕ → OrderedRootedTree d)
          (A : ℕ → OrthogonalMatrix (d + 1)),
          (∃ m, OrderedTreeNormalizedSweepAccurate d T A
            (ENNReal.ofReal eps) m) →
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
            (orderedTreeNormalizedSweepMixingTime d T A
              (ENNReal.ofReal eps) : ℝ) := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_orderedTree_normalized_lower_at_n_div_log_n
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  filter_upwards [hlower] with d hd
  intro T A hhit
  let t := orderedTreeNormalizedSweepMixingTime d T A
    (ENNReal.ofReal eps)
  have htAcc : OrderedTreeNormalizedSweepAccurate d T A
      (ENNReal.ofReal eps) t :=
    orderedTreeNormalizedSweepMixingTime_spec hhit
  apply le_of_not_gt
  intro ht
  have hfar := hd t ht.le (orderedTreePrefix T t) (insertionPrefix A t)
  exact (not_lt_of_ge (htAcc 1)) (hfar 1)

/-- Fixed absolute accuracy requires at least `(d+1)/100` varying tree
sweeps, eventually. -/
theorem eventually_orderedTreeFrobeniusSweepMixingTime_lower_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (T : ℕ → OrderedRootedTree d)
        (A : ℕ → OrthogonalMatrix (d + 1)),
        (∃ m, OrderedTreeFrobeniusSweepAccurate d T A
          (ENNReal.ofReal eps) m) →
        ((d + 1 : ℕ) : ℝ) / 100 ≤
          (orderedTreeFrobeniusSweepMixingTime d T A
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
  filter_upwards [eventually_orderedTree_absoluteLower_wasserstein_two heps,
      hzero] with d hlower hzero
  intro T A hhit
  let t := orderedTreeFrobeniusSweepMixingTime d T A
    (ENNReal.ofReal eps)
  have htAcc : OrderedTreeFrobeniusSweepAccurate d T A
      (ENNReal.ofReal eps) t := firstNatSatisfying_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : OrderedTreeFrobeniusSweepAccurate d T A
        (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        frobeniusWasserstein 2 (d + 1)
          (orderedTreeProcessLaw d 0 (orderedTreePrefix T 0)
            (insertionPrefix A 0) x)
          (haarProbability (OrthogonalMatrix (d + 1))) := by
      rw [orderedTreeProcessLaw_zero_frobeniusWasserstein_two]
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
    have hfar := hlower t htpos hdepth
      (orderedTreePrefix T t) (insertionPrefix A t) x
    exact (not_lt_of_ge (htAcc x)) hfar

theorem orderedTreeNormalizedSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    OrderedTreeNormalizedSweepAccurate d T A (ENNReal.ofReal eps)
      (normalizedSweepUpperCount d eps) := by
  intro x
  exact (orderedTree_normalized_exponential_bound_of_contraction d
    (normalizedSweepUpperCount d eps) hd
    (normalizedSweepUpperCount_pos d heps hepslt)
    (orderedTreePrefix T (normalizedSweepUpperCount d eps))
    (insertionPrefix A (normalizedSweepUpperCount d eps)) x
    (fun S ↦ correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
      d hd S)).trans
      (ENNReal.ofReal_le_ofReal
        (normalized_exponential_at_upperCount_le d heps))

theorem orderedTreeNormalizedSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    orderedTreeNormalizedSweepMixingTime d T A (ENNReal.ofReal eps) ≤
      normalizedSweepUpperCount d eps :=
  orderedTreeNormalizedSweepMixingTime_le
    (orderedTreeNormalizedSweepAccurate_upperCount
      d hd heps hepslt T A)

theorem orderedTreeFrobeniusSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    OrderedTreeFrobeniusSweepAccurate d T A (ENNReal.ofReal eps)
      (frobeniusSweepUpperCount d eps) := by
  by_cases hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)
  · intro x
    exact (orderedTree_frobenius_exponential_bound_of_contraction d
      (frobeniusSweepUpperCount d eps) hd
      (frobeniusSweepUpperCount_pos_of_lt d heps hepslt)
      (orderedTreePrefix T (frobeniusSweepUpperCount d eps))
      (insertionPrefix A (frobeniusSweepUpperCount d eps)) x
      (fun S ↦ correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
        d hd S)).trans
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
    rw [orderedTreeProcessLaw_zero_frobeniusWasserstein_two]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt 2 ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left sqrt_two_lt_pi.le (Real.sqrt_nonneg _)
      _ = Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ eps := hepsge

theorem orderedTreeFrobeniusSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    orderedTreeFrobeniusSweepMixingTime d T A (ENNReal.ofReal eps) ≤
      frobeniusSweepUpperCount d eps :=
  orderedTreeFrobeniusSweepMixingTime_le
    (orderedTreeFrobeniusSweepAccurate_upperCount d hd heps T A)

/-! ## The two post-proposition mixing-time corollaries -/

/-- **A logarithmic gap at fixed normalized accuracy for varying ordered-tree
sweeps.**  One positive constant works for every sufficiently large matrix
order, every infinite deterministic tree schedule, and every insertion
schedule. -/
theorem orderedTreeNormalizedSweepMixingTime_gap
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (T : ℕ → OrderedRootedTree d)
          (A : ℕ → OrthogonalMatrix (d + 1)),
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
              (orderedTreeNormalizedSweepMixingTime d T A
                (ENNReal.ofReal eps) : ℝ) ∧
            orderedTreeNormalizedSweepMixingTime d T A
                (ENNReal.ofReal eps) ≤
              normalizedSweepUpperCount d eps := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_orderedTreeNormalizedSweepMixingTime_lower
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [hlower, hdlarge] with d hld hd
  intro T A
  have hacc := orderedTreeNormalizedSweepAccurate_upperCount
    d hd heps hepslt T A
  exact ⟨hld T A ⟨normalizedSweepUpperCount d eps, hacc⟩,
    orderedTreeNormalizedSweepMixingTime_le hacc⟩

/-- **A logarithmic gap at fixed absolute accuracy for varying ordered-tree
sweeps.**  The lower constant is the manuscript's universal
`c_* = 1/100`. -/
theorem orderedTreeFrobeniusSweepMixingTime_gap_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (T : ℕ → OrderedRootedTree d)
        (A : ℕ → OrthogonalMatrix (d + 1)),
        ((d + 1 : ℕ) : ℝ) / 100 ≤
            (orderedTreeFrobeniusSweepMixingTime d T A
              (ENNReal.ofReal eps) : ℝ) ∧
          orderedTreeFrobeniusSweepMixingTime d T A
              (ENNReal.ofReal eps) ≤
            frobeniusSweepUpperCount d eps := by
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards
      [eventually_orderedTreeFrobeniusSweepMixingTime_lower_oneHundred heps,
        hdlarge] with d hld hd
  intro T A
  have hacc := orderedTreeFrobeniusSweepAccurate_upperCount
    d hd heps T A
  exact ⟨hld T A ⟨frobeniusSweepUpperCount d eps, hacc⟩,
    orderedTreeFrobeniusSweepMixingTime_le hacc⟩

end

end RotationMixing

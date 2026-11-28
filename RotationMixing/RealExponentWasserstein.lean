import RotationMixing.MainLower

/-!
# Wasserstein distance with a real exponent

The manuscript states its explicit lower bound for every real `p ≥ 1`.
The core development uses natural exponents because its quantitative upper and
asymptotic results only need `W₁` and `W₂`.  This file supplies the exact
real-exponent formulation and proves the displayed lower bound without adding
any assumptions.
-/

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

universe u

namespace Coupling

variable {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
  {μ ν : ProbabilityMeasure α}

/-- The transport `p`-moment for an arbitrary real exponent. -/
def realPCost (p : ℝ) (π : Coupling μ ν) : ℝ≥0∞ :=
  π.cost (fun z ↦ edist z.1 z.2 ^ p)

end Coupling

section RealExponent

variable {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The infimum of real-exponent transport moments. -/
def realOptimalCost (p : ℝ) (μ ν : ProbabilityMeasure α) : ℝ≥0∞ :=
  optimalCostOf (fun z ↦ edist z.1 z.2 ^ p) μ ν

/-- Extended-valued Wasserstein distance for a real exponent `p`. -/
def realWasserstein (p : ℝ) (μ ν : ProbabilityMeasure α) : ℝ≥0∞ :=
  realOptimalCost p μ ν ^ p⁻¹

theorem realOptimalCost_le_realPCost (p : ℝ)
    {μ ν : ProbabilityMeasure α} (π : Coupling μ ν) :
    realOptimalCost p μ ν ≤ π.realPCost p :=
  optimalCostOf_le_cost _ π

/-- A uniform lower bound on every real `p`-moment gives the corresponding
lower bound after taking the `p`-th root. -/
theorem le_realWasserstein_of_cost_le {p : ℝ} (hp : 0 < p)
    {μ ν : ProbabilityMeasure α} {a : ℝ≥0∞}
    (h : ∀ π : Coupling μ ν, a ^ p ≤ π.realPCost p) :
    a ≤ realWasserstein p μ ν := by
  have ha : a ^ p ≤ realOptimalCost p μ ν := by
    apply le_optimalCostOf
    exact h
  rw [realWasserstein]
  calc
    a = a ^ (p * p⁻¹) := by rw [mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
    _ = (a ^ p) ^ p⁻¹ := ENNReal.rpow_mul ..
    _ ≤ realOptimalCost p μ ν ^ p⁻¹ :=
      ENNReal.rpow_le_rpow ha (inv_nonneg.2 hp.le)

end RealExponent

/-! ## The manuscript's two metric conventions -/

/-- Real-exponent Wasserstein distance in the unnormalized Frobenius metric. -/
def frobeniusWassersteinReal (p : ℝ) (n : ℕ)
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) : ℝ≥0∞ :=
  realWasserstein p μ ν

/-- Real-exponent Wasserstein distance for
`ρ(U,V) = ‖U-V‖_F / sqrt(n)`. -/
def normalizedWassersteinReal (p : ℝ) (n : ℕ)
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) : ℝ≥0∞ :=
  frobeniusWassersteinReal p n μ ν / ENNReal.ofReal (Real.sqrt n)

/-- Equation `(Wscaling)` for every real exponent. -/
theorem frobeniusWassersteinReal_eq_sqrt_mul_normalized
    {p : ℝ} {n : ℕ} (hn : 0 < n)
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) :
    frobeniusWassersteinReal p n μ ν =
      ENNReal.ofReal (Real.sqrt n) * normalizedWassersteinReal p n μ ν := by
  rw [normalizedWassersteinReal]
  exact (ENNReal.mul_div_cancel (by positivity :
    ENNReal.ofReal (Real.sqrt n) ≠ 0) (by simp)).symm

/-- Cancelling the ambient `sqrt n` conversion after a normalized distance
lower bound. -/
theorem normalized_real_scale_cancel {n : ℕ} (hn : 0 < n)
    {a : ℝ} (ha : 0 ≤ a) (q : ℝ≥0∞) :
    (ENNReal.ofReal (a * Real.sqrt n) * q) /
        ENNReal.ofReal (Real.sqrt n) = ENNReal.ofReal a * q := by
  rw [ENNReal.ofReal_mul ha]
  rw [show ENNReal.ofReal a * ENNReal.ofReal √(n : ℝ) * q =
      (ENNReal.ofReal a * q) * ENNReal.ofReal √(n : ℝ) by ac_rfl]
  exact ENNReal.mul_div_cancel_right (by positivity) (by simp)

/-! ## Real-exponent support separation -/

/-- Lemma `lem:separation` in normalized coordinates, for every real
`p > 0`. -/
theorem normalizedFiniteNetSeparationReal {n : ℕ} (hn : 0 < n)
    {source target : ProbabilityMeasure (OrthogonalMatrix n)}
    (Z : Finset (OrthogonalMatrix n)) {S : Set (OrthogonalMatrix n)}
    (hS : MeasurableSet S)
    (hsource : (source : Measure (OrthogonalMatrix n)) S = 1)
    {delta R : ℝ} (_hdelta : 0 ≤ delta) (_hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ z ∈ Z, normalizedDistance x z ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ z ∈ Z,
      (target : Measure (OrthogonalMatrix n)) (normalizedBallEvent z R) ≤ B)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (R - delta) *
        (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ^ p⁻¹ ≤
      normalizedWassersteinReal p n source target := by
  let U := normalizedFiniteBallUnion Z R
  have hU : MeasurableSet U := measurableSet_normalizedFiniteBallUnion Z R
  have hUcard : (target : Measure (OrthogonalMatrix n)) U ≤
      (Z.card : ℝ≥0∞) * B :=
    measure_normalizedFiniteBallUnion_le Z R hball
  have hUone : (target : Measure (OrthogonalMatrix n)) U ≤ 1 := by
    simpa using (measure_mono (subset_univ U) :
      (target : Measure (OrthogonalMatrix n)) U ≤
        (target : Measure (OrthogonalMatrix n)) Set.univ)
  have hUmin : (target : Measure (OrthogonalMatrix n)) U ≤
      min 1 ((Z.card : ℝ≥0∞) * B) := le_min hUone hUcard
  have hfar : 1 - min 1 ((Z.card : ℝ≥0∞) * B) ≤
      (target : Measure (OrthogonalMatrix n)) Uᶜ := by
    rw [measure_compl hU (by finiteness), measure_univ]
    exact tsub_le_tsub_left hUmin 1
  let q : ℝ≥0∞ := 1 - min 1 ((Z.card : ℝ≥0∞) * B)
  have hmoment :
      ENNReal.ofReal ((R - delta) * Real.sqrt n) ^ p * q ≤
        realOptimalCost p source target := by
    apply supportSeparationCost
      (fun w : OrthogonalMatrix n × OrthogonalMatrix n ↦ edist w.1 w.2 ^ p)
      hS hU.compl hsource hfar
    intro x hx y hy
    obtain ⟨z, hzZ, hxz⟩ := hnet x hx
    have hyz : R < normalizedDistance y z := by
      by_contra hnot
      have hyball : y ∈ normalizedBallEvent z R := le_of_not_gt hnot
      exact hy (by
        apply Set.mem_iUnion_of_mem z
        apply Set.mem_iUnion_of_mem hzZ
        exact hyball)
    have hnorm : R - delta ≤ normalizedDistance x y := by
      have htri := normalizedDistance_triangle y x z
      rw [normalizedDistance_comm y x] at htri
      linarith
    have hsqrt : 0 < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hmetric : normalizedDistance x y = dist x y / Real.sqrt n := by
      simp only [normalizedDistance, frobeniusDistance, Subtype.dist_eq,
        dist_eq_norm]
    rw [hmetric] at hnorm
    have hdist : (R - delta) * Real.sqrt n ≤ dist x y :=
      (le_div_iff₀ hsqrt).mp hnorm
    rw [edist_dist]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist) hp.le
  have hroot := ENNReal.rpow_le_rpow hmoment (inv_nonneg.2 hp.le)
  rw [normalizedWassersteinReal, frobeniusWassersteinReal, realWasserstein]
  have hraw : ENNReal.ofReal ((R - delta) * Real.sqrt n) * q ^ p⁻¹ ≤
      realOptimalCost p source target ^ p⁻¹ := by
    calc
      ENNReal.ofReal ((R - delta) * Real.sqrt n) * q ^ p⁻¹ =
        (ENNReal.ofReal ((R - delta) * Real.sqrt n) ^ p * q) ^ p⁻¹ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
          ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
      _ ≤ realOptimalCost p source target ^ p⁻¹ := hroot
  have hdiv := ENNReal.div_le_div_right hraw (ENNReal.ofReal (Real.sqrt n))
  rw [normalized_real_scale_cancel hn (sub_nonneg.2 _hR.le) (q ^ p⁻¹)] at hdiv
  exact hdiv

/-! ## The exact real-`p` explicit lower theorem -/

/-- **Explicit finite-dimensional lower bound (Theorem 2.2), with the
manuscript's exact quantifier `p ≥ 1`.** -/
theorem explicitLowerBound_realExponent_succ_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      normalizedWassersteinReal p (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_processSupport_cover_one_div_four d hm
      (adjacentSweepSupLipschitz_sharp d (by omega)) A x
  have hcard : Z.card ≤ supportCoverCard (d + 1) m := by
    simpa [supportCoverCard] using hZcard
  have hRlt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (haarBallConstant (d + 1)) := by
    intro z _hz
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound
      (by omega : 0 < d + 1) (by norm_num) hRlt (by norm_num) (by norm_num)
      (orthogonalHaar_hasOneStepHaarColumnCapBound
        (a := (3 / 4 : ℝ)) (by norm_num) (by norm_num)) z
  have hsep := normalizedFiniteNetSeparationReal (n := d + 1) (by omega)
    (source := processLaw d m A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_samplerRange d m A x)
    (processLaw_samplerRange_eq_one d m A x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by simpa [samplerRange, processSupport] using hnet) hball
    (lt_of_lt_of_le zero_lt_one hp)
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hprod : (Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1)) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1)) :=
    mul_le_mul_of_nonneg_right hcardENN (by positivity)
  have hmin : min 1 ((Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1))) ≤
      min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) :=
    min_le_min_left 1 hprod
  have hq : ENNReal.ofReal (1 - separationError (d + 1) m) ≤
      1 - min 1 ((Z.card : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) := by
    calc
      ENNReal.ofReal (1 - separationError (d + 1) m) =
          1 - ENNReal.ofReal (separationError (d + 1) m) := by
        rw [ENNReal.ofReal_sub 1
          (separationError_mem_unitInterval (d + 1) m).1]
        norm_num
      _ = 1 - min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) := by
        rw [ofReal_separationError]
      _ ≤ 1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
        tsub_le_tsub_left hmin 1
  have hroot := ENNReal.rpow_le_rpow hq (inv_nonneg.2 (lt_of_lt_of_le zero_lt_one hp).le)
  calc
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      ENNReal.ofReal (1 / 4 : ℝ) *
        (1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1)))) ^ p⁻¹ :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ normalizedWassersteinReal p (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
      norm_num at hsep ⊢
      exact hsep

end

end RotationMixing

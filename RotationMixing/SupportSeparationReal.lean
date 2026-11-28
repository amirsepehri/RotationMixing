import RotationMixing.RealExponentWasserstein

/-!
# Real-exponent finite-net separation

This file gives the generic metric-space form of TeX Lemma `lem:separation`
for every real exponent `p > 0`.  It is the real-exponent analogue of
`finiteNetSeparationCost` and `finiteNetSeparationWasserstein`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RotationMixing

noncomputable section

universe u

section FiniteNetReal

variable {alpha : Type u} [PseudoMetricSpace alpha] [MeasurableSpace alpha]
  [BorelSpace alpha]
  {source target : ProbabilityMeasure alpha}

/-- The finite-net separation lower bound on the optimal transport moment for
an arbitrary real exponent `p > 0`.

This is the unrooted form of TeX Lemma `lem:separation`. -/
theorem finiteNetSeparationRealCost {iota : Type*} (I : Finset iota)
    (z : iota → alpha) {S : Set alpha} (hS : MeasurableSet S)
    (hsource : (source : Measure alpha) S = 1)
    {delta R : ℝ} (_hdelta : 0 ≤ delta) (_hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ i ∈ I, dist x (z i) ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) ≤ B)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (R - delta) ^ p *
        (1 - min 1 ((I.card : ℝ≥0∞) * B)) ≤
      realOptimalCost p source target := by
  let U : Set alpha := finiteBallUnion I z R
  have hU : MeasurableSet U := measurableSet_finiteBallUnion I z R
  have hU_card : (target : Measure alpha) U ≤ (I.card : ℝ≥0∞) * B :=
    measure_finiteBallUnion_le I z R hball
  have hU_one : (target : Measure alpha) U ≤ 1 := by
    simpa using (measure_mono (subset_univ U) :
      (target : Measure alpha) U ≤ (target : Measure alpha) Set.univ)
  have hU_min : (target : Measure alpha) U ≤
      min 1 ((I.card : ℝ≥0∞) * B) := le_min hU_one hU_card
  have hfar_mass : 1 - min 1 ((I.card : ℝ≥0∞) * B) ≤
      (target : Measure alpha) Uᶜ := by
    rw [measure_compl hU (by finiteness), measure_univ]
    exact tsub_le_tsub_left hU_min 1
  apply supportSeparationCost
    (fun w : alpha × alpha ↦ edist w.1 w.2 ^ p)
    hS hU.compl hsource hfar_mass
  intro x hx y hy
  obtain ⟨i, hi, hxi⟩ := hnet x hx
  have hy_not_ball : y ∉ Metric.ball (z i) R := by
    intro hyi
    exact hy (by
      simp only [U, finiteBallUnion, mem_iUnion]
      exact ⟨i, ⟨hi, hyi⟩⟩)
  have hRzy : R ≤ dist (z i) y := by
    simpa only [Metric.mem_ball, not_lt, dist_comm] using hy_not_ball
  have hdist : R - delta ≤ dist x y := by
    have htri := dist_triangle (z i) x y
    rw [dist_comm (z i) x] at htri
    linarith
  rw [edist_dist]
  exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hdist) hp.le

/-- The generic real-exponent form of TeX Lemma `lem:separation`.

If `source` is supported on a set covered by radius-`delta` balls about a
finite net `I`, while every radius-`R` ball about the net has `target` mass at
most `B`, then the real-`p` Wasserstein distance has the displayed lower bound.
-/
theorem finiteNetSeparationRealWasserstein {iota : Type*} (I : Finset iota)
    (z : iota → alpha) {S : Set alpha} (hS : MeasurableSet S)
    (hsource : (source : Measure alpha) S = 1)
    {delta R : ℝ} (hdelta : 0 ≤ delta) (hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ i ∈ I, dist x (z i) ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) ≤ B)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (R - delta) *
        (1 - min 1 ((I.card : ℝ≥0∞) * B)) ^ p⁻¹ ≤
      realWasserstein p source target := by
  let q : ℝ≥0∞ := 1 - min 1 ((I.card : ℝ≥0∞) * B)
  have hmoment : ENNReal.ofReal (R - delta) ^ p * q ≤
      realOptimalCost p source target :=
    finiteNetSeparationRealCost I z hS hsource hdelta hR hnet hball hp
  have hroot := ENNReal.rpow_le_rpow hmoment (inv_nonneg.2 hp.le)
  rw [realWasserstein]
  calc
    ENNReal.ofReal (R - delta) * q ^ p⁻¹ =
        (ENNReal.ofReal (R - delta) ^ p * q) ^ p⁻¹ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
        ← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
    _ ≤ realOptimalCost p source target ^ p⁻¹ := hroot

/-- Short canonical name for `finiteNetSeparationRealWasserstein`, parallel to
`normalizedFiniteNetSeparationReal`. -/
theorem finiteNetSeparationReal {iota : Type*} (I : Finset iota)
    (z : iota → alpha) {S : Set alpha} (hS : MeasurableSet S)
    (hsource : (source : Measure alpha) S = 1)
    {delta R : ℝ} (hdelta : 0 ≤ delta) (hR : delta < R)
    (hnet : ∀ x ∈ S, ∃ i ∈ I, dist x (z i) ≤ delta)
    {B : ℝ≥0∞}
    (hball : ∀ i ∈ I, (target : Measure alpha) (Metric.ball (z i) R) ≤ B)
    {p : ℝ} (hp : 0 < p) :
    ENNReal.ofReal (R - delta) *
        (1 - min 1 ((I.card : ℝ≥0∞) * B)) ^ p⁻¹ ≤
      realWasserstein p source target :=
  finiteNetSeparationRealWasserstein I z hS hsource hdelta hR hnet hball hp

end FiniteNetReal

end

end RotationMixing

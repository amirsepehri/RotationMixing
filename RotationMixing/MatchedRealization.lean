import RotationMixing.MainUpper

/-!
# Label-aware realization of component-matched laws

The determinant parity is an external label, so the realization map into the
full orthogonal group may depend on that label.  This file converts an
intrinsic component-matched transport bound into ordinary Wasserstein distance
after such a realization.
-/

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace RotationMixing

noncomputable section

namespace MatchedComponentPair

variable {α β : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [PseudoEMetricSpace β] [MeasurableSpace β]

/-- Realize the left component conditionals using a label-dependent map. -/
def realizedLeft (L : MatchedComponentPair α) (f : Bool → α → β)
    (hf : ∀ sigma, Measurable (f sigma)) : ProbabilityMeasure β :=
  probabilityMixture L.weight L.weight_sum
    (fun sigma ↦ (L.left sigma).map (hf sigma).aemeasurable)

/-- Realize the right component conditionals using a label-dependent map. -/
def realizedRight (L : MatchedComponentPair α) (f : Bool → α → β)
    (hf : ∀ sigma, Measurable (f sigma)) : ProbabilityMeasure β :=
  probabilityMixture L.weight L.weight_sum
    (fun sigma ↦ (L.right sigma).map (hf sigma).aemeasurable)

/-- A family of intrinsic component couplings gives a coupling of the two
realized mixtures. -/
def realizedCoupling (L : MatchedComponentPair α) (pi : L.CouplingFamily)
    (f : Bool → α → β) (hf : ∀ sigma, Measurable (f sigma)) :
    Coupling (L.realizedLeft f hf) (L.realizedRight f hf) :=
  Coupling.mixture L.weight L.weight_sum _ _
    (fun sigma ↦ (pi sigma).map (hf sigma) (hf sigma))

variable [BorelSpace α] [SecondCountableTopology α]
  [BorelSpace β] [SecondCountableTopology β]

/-- A coupling supported in a set of diameter at most `D` has quadratic
transport cost at most `D²`. -/
theorem coupling_pCost_two_le_of_edist_le
    {mu nu : ProbabilityMeasure α} (pi : Coupling mu nu) (D : ℝ≥0∞)
    (hD : ∀ x y : α, edist x y ≤ D) :
    pi.pCost 2 ≤ D ^ 2 := by
  rw [Coupling.pCost]
  calc
    (∫⁻ z, edist z.1 z.2 ^ 2 ∂(pi.joint : Measure (α × α))) ≤
        ∫⁻ _z : α × α, D ^ 2 ∂(pi.joint : Measure (α × α)) := by
      apply lintegral_mono
      intro z
      exact pow_le_pow_left' (hD z.1 z.2) 2
    _ = D ^ 2 := by simp

/-- If the common component state space has diameter at most `D`, every
matched pair of component laws has component Wasserstein distance at most
`D`. -/
theorem wasserstein_le_of_edist_le (L : MatchedComponentPair α)
    (D : ℝ≥0∞) (hD : ∀ x y : α, edist x y ≤ D) :
    L.wasserstein ≤ D := by
  let pi : L.CouplingFamily :=
    fun sigma ↦ Coupling.product (L.left sigma) (L.right sigma)
  have hcost : (L.bundleCouplings pi).costSq ≤ D ^ 2 := by
    unfold ComponentCoupling.costSq
    calc
      (∑ sigma, (L.weight sigma : ℝ≥0∞) * (pi sigma).pCost 2) ≤
          ∑ sigma, (L.weight sigma : ℝ≥0∞) * D ^ 2 := by
        apply Finset.sum_le_sum
        intro sigma _
        exact mul_le_mul_of_nonneg_left
          (coupling_pCost_two_le_of_edist_le (pi sigma) D hD) bot_le
      _ = (∑ sigma, (L.weight sigma : ℝ≥0∞)) * D ^ 2 := by
        rw [Finset.sum_mul]
      _ = D ^ 2 := by
        have hw : (∑ sigma, (L.weight sigma : ℝ≥0∞)) = 1 := by
          exact_mod_cast L.weight_sum
        rw [hw, one_mul]
  unfold MatchedComponentPair.wasserstein
  calc
    L.optimalCostSq ^ ((2 : ℝ)⁻¹) ≤
        ((L.bundleCouplings pi).costSq) ^ ((2 : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow (L.optimalCostSq_le pi) (by positivity)
    _ ≤ (D ^ 2) ^ ((2 : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow hcost (by positivity)
    _ = D := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num

/-- Squared transport cost of a realized coupling, under a uniform
within-component Lipschitz bound. -/
theorem realizedCoupling_pCost_le (L : MatchedComponentPair α)
    (pi : L.CouplingFamily) (f : Bool → α → β)
    (hf : ∀ sigma, Measurable (f sigma)) (c : ℝ≥0)
    (hscale : ∀ sigma x y,
      edist (f sigma x) (f sigma y) ≤ (c : ℝ≥0∞) * edist x y) :
    (L.realizedCoupling pi f hf).pCost 2 ≤
      (c : ℝ≥0∞) ^ 2 * (L.bundleCouplings pi).costSq := by
  unfold realizedCoupling realizedLeft realizedRight
  rw [Coupling.pCost_mixture]
  unfold ComponentCoupling.costSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro sigma _
  calc
    (L.weight sigma : ℝ≥0∞) *
        ((pi sigma).map (hf sigma) (hf sigma)).pCost 2 ≤
      (L.weight sigma : ℝ≥0∞) *
        ((c : ℝ≥0∞) ^ 2 * (pi sigma).pCost 2) :=
      mul_le_mul_of_nonneg_left
        ((pi sigma).pCost_map_le_of_edist_le_mul
          (hf sigma) c (hscale sigma)) bot_le
    _ = (c : ℝ≥0∞) ^ 2 *
        ((L.weight sigma : ℝ≥0∞) * (pi sigma).pCost 2) := by
      ac_rfl

/-- The ordinary optimal squared cost after realization is controlled by the
component-matched optimum. -/
theorem optimalCost_realized_le (L : MatchedComponentPair α)
    (f : Bool → α → β) (hf : ∀ sigma, Measurable (f sigma)) (c : ℝ≥0)
    (hscale : ∀ sigma x y,
      edist (f sigma x) (f sigma y) ≤ (c : ℝ≥0∞) * edist x y) :
    optimalCost 2 (L.realizedLeft f hf) (L.realizedRight f hf) ≤
      (c : ℝ≥0∞) ^ 2 * L.optimalCostSq := by
  unfold optimalCostSq
  simp only [sInf_range]
  rw [ENNReal.mul_iInf (a := (c : ℝ≥0∞) ^ 2) (by simp)]
  apply le_iInf
  intro pi
  exact (optimalCost_le_pCost 2 (L.realizedCoupling pi f hf)).trans
    (L.realizedCoupling_pCost_le pi f hf c hscale)

/-- Label-aware realization multiplies component-matched quadratic
Wasserstein distance by at most `c`. -/
theorem wasserstein_realized_le (L : MatchedComponentPair α)
    (f : Bool → α → β) (hf : ∀ sigma, Measurable (f sigma)) (c : ℝ≥0)
    (hscale : ∀ sigma x y,
      edist (f sigma x) (f sigma y) ≤ (c : ℝ≥0∞) * edist x y) :
    RotationMixing.wasserstein 2 (L.realizedLeft f hf) (L.realizedRight f hf) ≤
      (c : ℝ≥0∞) * L.wasserstein := by
  unfold RotationMixing.wasserstein MatchedComponentPair.wasserstein
  calc
    (optimalCost 2 (L.realizedLeft f hf) (L.realizedRight f hf)) ^
        ((2 : ℝ)⁻¹) ≤
      ((c : ℝ≥0∞) ^ 2 * L.optimalCostSq) ^ ((2 : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow (L.optimalCost_realized_le f hf c hscale)
        (by positivity)
    _ = (c : ℝ≥0∞) * L.optimalCostSq ^ ((2 : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg]
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      · positivity

end MatchedComponentPair

end

end RotationMixing

import RotationMixing.Transport
import RotationMixing.Quantitative
import RotationMixing.MatrixGeometry
import RotationMixing.Haar
import RotationMixing.IntrinsicComponent

/-!
# Kernel contraction and iteration

This file isolates the measure-theoretic assembly that follows the analytic
one-sweep estimate.  A parity-conditioned kernel comes with explicit lifts to
couplings; `ParityCouplingKernel.Contracts` is the sole sampler-specific
hypothesis.  From it we construct the fair-parity component coupling, pass to
the component-matched Wasserstein infimum, insert arbitrary deterministic
isometries, and iterate over an inhomogeneous sequence of sweeps.

The final section converts the iterated estimate into the constants
`diameterConstant n * contractionRate n ^ m` and
`pi * exp (-(m : R) / n)` appearing in the manuscript.
-/

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace RotationMixing

universe u

noncomputable section

/-- Finite convex mixture of probability measures. -/
def probabilityMixture {α : Type u} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure α) : ProbabilityMeasure α :=
  ⟨∑ i, (w i : ℝ≥0∞) • (μ i : Measure α), by
    rw [isProbabilityMeasure_iff]
    simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast hw⟩

@[simp]
theorem probabilityMixture_toMeasure {α : Type u} [MeasurableSpace α]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure α) :
    (probabilityMixture w hw μ : Measure α) =
      ∑ i, (w i : ℝ≥0∞) • (μ i : Measure α) := rfl

theorem probabilityMixture_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure α) {f : α → β} (hf : Measurable f) :
    (probabilityMixture w hw μ).map hf.aemeasurable =
      probabilityMixture w hw (fun i ↦ (μ i).map hf.aemeasurable) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, probabilityMixture_toMeasure]
  rw [Measure.map_finset_sum' hf.aemeasurable]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Measure.map_smul]

namespace Coupling

/-- Mix finitely many couplings with common convex weights. -/
def mixture {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (μ : ι → ProbabilityMeasure α) (ν : ι → ProbabilityMeasure β)
    (π : ∀ i, Coupling (μ i) (ν i)) :
    Coupling (probabilityMixture w hw μ) (probabilityMixture w hw ν) where
  joint := probabilityMixture w hw (fun i ↦ (π i).joint)
  map_fst := by
    rw [probabilityMixture_map w hw (fun i ↦ (π i).joint) measurable_fst]
    congr 1
    funext i
    exact (π i).map_fst
  map_snd := by
    rw [probabilityMixture_map w hw (fun i ↦ (π i).joint) measurable_snd]
    congr 1
    funext i
    exact (π i).map_snd

theorem pCost_mixture {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (μ ν : ι → ProbabilityMeasure α) (π : ∀ i, Coupling (μ i) (ν i)) (p : ℕ) :
    (mixture w hw μ ν π).pCost p = ∑ i, (w i : ℝ≥0∞) * (π i).pCost p := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ p ∂
    (∑ i, (w i : ℝ≥0∞) • ((π i).joint : Measure (α × α)))) = _
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_smul_measure]
  rfl

end Coupling

/-- A determinant-matched coupling, represented by common component weights and
a coupling of the two conditional laws in each component. -/
structure ComponentCoupling (α : Type*) [MeasurableSpace α] where
  weight : Bool → ℝ≥0
  weight_sum : ∑ sigma, weight sigma = 1
  left : Bool → ProbabilityMeasure α
  right : Bool → ProbabilityMeasure α
  coupling : ∀ sigma, Coupling (left sigma) (right sigma)

namespace ComponentCoupling

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The full left marginal obtained by forgetting the component label. -/
def leftMixture (C : ComponentCoupling α) : ProbabilityMeasure α :=
  probabilityMixture C.weight C.weight_sum C.left

/-- The full right marginal obtained by forgetting the component label. -/
def rightMixture (C : ComponentCoupling α) : ProbabilityMeasure α :=
  probabilityMixture C.weight C.weight_sum C.right

/-- Forgetting the component label gives an ordinary coupling. -/
def forget (C : ComponentCoupling α) : Coupling C.leftMixture C.rightMixture :=
  Coupling.mixture C.weight C.weight_sum C.left C.right C.coupling

/-- Squared cost of a specified determinant-matched coupling. -/
def costSq (C : ComponentCoupling α) : ℝ≥0∞ :=
  ∑ sigma, (C.weight sigma : ℝ≥0∞) * (C.coupling sigma).pCost 2

/-- Root-mean-square intrinsic cost of a specified determinant-matched coupling. -/
def rmsCost (C : ComponentCoupling α) : ℝ≥0∞ :=
  C.costSq ^ ((2 : ℝ)⁻¹)

theorem pCost_forget (C : ComponentCoupling α) : C.forget.pCost 2 = C.costSq := by
  exact Coupling.pCost_mixture C.weight C.weight_sum C.left C.right C.coupling 2

theorem wasserstein_le_rmsCost (C : ComponentCoupling α) :
    wasserstein 2 C.leftMixture C.rightMixture ≤ C.rmsCost := by
  simpa [rmsCost, pCost_forget] using wasserstein_le_of_coupling 2 (by norm_num) C.forget

/-- Push both conditional marginals and their couplings through one measurable map. -/
def map {β : Type*} [PseudoEMetricSpace β] [MeasurableSpace β]
    (C : ComponentCoupling α) (f : α → β) (hf : Measurable f) : ComponentCoupling β where
  weight := C.weight
  weight_sum := C.weight_sum
  left sigma := (C.left sigma).map hf.aemeasurable
  right sigma := (C.right sigma).map hf.aemeasurable
  coupling sigma := (C.coupling sigma).map hf hf

theorem costSq_map_of_edist_eq [BorelSpace α] [SecondCountableTopology α]
    {β : Type*} [PseudoEMetricSpace β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β]
    (C : ComponentCoupling α) (f : α → β) (hf : Measurable f)
    (hiso : ∀ x y, edist (f x) (f y) = edist x y) :
    (C.map f hf).costSq = C.costSq := by
  unfold costSq map
  apply Finset.sum_congr rfl
  intro sigma _
  rw [(C.coupling sigma).pCost_map_of_edist_eq 2 hf hiso]

theorem rmsCost_map_of_edist_eq [BorelSpace α] [SecondCountableTopology α]
    {β : Type*} [PseudoEMetricSpace β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β]
    (C : ComponentCoupling α) (f : α → β) (hf : Measurable f)
    (hiso : ∀ x y, edist (f x) (f y) = edist x y) :
    (C.map f hf).rmsCost = C.rmsCost := by
  rw [rmsCost, rmsCost, costSq_map_of_edist_eq C f hf hiso]

end ComponentCoupling

/-- Two laws with a common determinant-component mass vector, represented by
their conditional probability measures. -/
structure MatchedComponentPair (α : Type*) [MeasurableSpace α] where
  weight : Bool → ℝ≥0
  weight_sum : ∑ sigma, weight sigma = 1
  left : Bool → ProbabilityMeasure α
  right : Bool → ProbabilityMeasure α

namespace MatchedComponentPair

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- A family of couplings of the component conditionals. -/
abbrev CouplingFamily (L : MatchedComponentPair α) :=
  ∀ sigma, Coupling (L.left sigma) (L.right sigma)

instance couplingFamilyNonempty (L : MatchedComponentPair α) :
    Nonempty L.CouplingFamily :=
  ⟨fun sigma ↦ Coupling.product (L.left sigma) (L.right sigma)⟩

/-- Bundle a family of conditional couplings with its component laws. -/
def bundleCouplings (L : MatchedComponentPair α) (π : L.CouplingFamily) :
    ComponentCoupling α where
  weight := L.weight
  weight_sum := L.weight_sum
  left := L.left
  right := L.right
  coupling := π

def leftMixture (L : MatchedComponentPair α) : ProbabilityMeasure α :=
  probabilityMixture L.weight L.weight_sum L.left

def rightMixture (L : MatchedComponentPair α) : ProbabilityMeasure α :=
  probabilityMixture L.weight L.weight_sum L.right

/-- Least expected squared intrinsic cost among determinant-matched couplings. -/
def optimalCostSq (L : MatchedComponentPair α) : ℝ≥0∞ :=
  sInf (Set.range fun π : L.CouplingFamily ↦ (L.bundleCouplings π).costSq)

/-- The component-matched Wasserstein quantity from the manuscript. -/
def wasserstein (L : MatchedComponentPair α) : ℝ≥0∞ :=
  L.optimalCostSq ^ ((2 : ℝ)⁻¹)

theorem optimalCostSq_le (L : MatchedComponentPair α) (π : L.CouplingFamily) :
    L.optimalCostSq ≤ (L.bundleCouplings π).costSq :=
  sInf_le ⟨π, rfl⟩

/-- Forgetting determinant matching can only decrease optimal transport cost. -/
theorem ordinary_optimalCost_le (L : MatchedComponentPair α) :
    optimalCost 2 L.leftMixture L.rightMixture ≤ L.optimalCostSq := by
  apply le_sInf
  rintro _ ⟨π, rfl⟩
  exact optimalCost_le_pCost 2 (L.bundleCouplings π).forget |>.trans_eq
    (ComponentCoupling.pCost_forget (L.bundleCouplings π))

theorem ordinary_wasserstein_le (L : MatchedComponentPair α) :
    RotationMixing.wasserstein 2 L.leftMixture L.rightMixture ≤ L.wasserstein := by
  exact ENNReal.rpow_le_rpow L.ordinary_optimalCost_le (by positivity)

/-- Toggle every external determinant label by a fixed parity.  The
conditional state itself is unchanged; this is the operation needed after a
deterministic orthogonal insertion whose determinant may be negative. -/
def relabel (L : MatchedComponentPair α) (parity : Bool) :
    MatchedComponentPair α where
  weight sigma := L.weight (xor parity sigma)
  weight_sum := by
    cases parity <;>
      simpa [Fintype.univ_bool, add_comm] using L.weight_sum
  left sigma := L.left (xor parity sigma)
  right sigma := L.right (xor parity sigma)

/-- Relabel a prescribed family of component couplings. -/
def relabelCouplingFamily (L : MatchedComponentPair α) (parity : Bool)
    (pi : L.CouplingFamily) : (L.relabel parity).CouplingFamily :=
  fun sigma ↦ pi (xor parity sigma)

/-- Relabeling cannot increase the optimized component-matched squared cost. -/
theorem optimalCostSq_relabel_le (L : MatchedComponentPair α) (parity : Bool) :
    (L.relabel parity).optimalCostSq ≤ L.optimalCostSq := by
  unfold optimalCostSq
  simp only [sInf_range]
  apply le_iInf
  intro pi
  calc
    (⨅ outPi : (L.relabel parity).CouplingFamily,
        ((L.relabel parity).bundleCouplings outPi).costSq) ≤
        ((L.relabel parity).bundleCouplings
          (L.relabelCouplingFamily parity pi)).costSq := iInf_le _ _
    _ = (L.bundleCouplings pi).costSq := by
      simp only [ComponentCoupling.costSq, bundleCouplings, relabel,
        relabelCouplingFamily, Fintype.univ_bool, Finset.sum_insert,
        Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_singleton]
      cases parity
      · have hff : (false ^^ false) = false := by decide
        have hft : (false ^^ true) = true := by decide
        rw [hff, hft]
      · have htf : (true ^^ false) = true := by decide
        have htt : (true ^^ true) = false := by decide
        rw [htf, htt]
        ac_rfl

/-- Root-mean-square component transport is invariant up to the direction
needed for iteration under a parity relabeling. -/
theorem wasserstein_relabel_le (L : MatchedComponentPair α) (parity : Bool) :
    (L.relabel parity).wasserstein ≤ L.wasserstein := by
  unfold wasserstein
  exact ENNReal.rpow_le_rpow (L.optimalCostSq_relabel_le parity) (by positivity)

end MatchedComponentPair

/-- A probability-law transformer. -/
abbrev LawKernel (α : Type*) [MeasurableSpace α] :=
  ProbabilityMeasure α → ProbabilityMeasure α

/-- The two parity-conditioned sweep kernels, together with a chosen lifting of
each kernel to couplings. The analytic one-sweep estimate is kept separate. -/
structure ParityCouplingKernel (α : Type*) [MeasurableSpace α] where
  law : Bool → LawKernel α
  lift : ∀ parity {μ ν : ProbabilityMeasure α},
    Coupling μ ν → Coupling (law parity μ) (law parity ν)

namespace ParityCouplingKernel

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The global conditional one-sweep contraction property. This is the sole
analytic input expected from the differential/path-coupling argument. -/
def Contracts (K : ParityCouplingKernel α) (r : ℝ≥0) : Prop :=
  ∀ parity {μ ν : ProbabilityMeasure α} (π : Coupling μ ν),
    (K.lift parity π).pCost 2 ≤ (r : ℝ≥0∞) ^ 2 * π.pCost 2

/-- The fair output-component weights of an unconditioned parity choice. -/
def fairWeight (_ : Bool) : ℝ≥0 := 1 / 2

@[simp]
theorem fairWeight_sum : ∑ omega, fairWeight omega = 1 := by
  norm_num [fairWeight, Fintype.univ_bool]

/-- Conditional output coupling for one fixed output component. Input
component `sigma` uses parity `omega xor sigma`. -/
def outputConditional (K : ParityCouplingKernel α) (C : ComponentCoupling α)
    (omega : Bool) : Coupling
      (probabilityMixture C.weight C.weight_sum
        (fun sigma ↦ K.law (xor omega sigma) (C.left sigma)))
      (probabilityMixture C.weight C.weight_sum
        (fun sigma ↦ K.law (xor omega sigma) (C.right sigma))) :=
  Coupling.mixture C.weight C.weight_sum _ _
    (fun sigma ↦ K.lift (xor omega sigma) (C.coupling sigma))

/-- The component-matched coupling after one fair-parity sweep. -/
def fullSweep (K : ParityCouplingKernel α) (C : ComponentCoupling α) :
    ComponentCoupling α where
  weight := fairWeight
  weight_sum := fairWeight_sum
  left omega := probabilityMixture C.weight C.weight_sum
    (fun sigma ↦ K.law (xor omega sigma) (C.left sigma))
  right omega := probabilityMixture C.weight C.weight_sum
    (fun sigma ↦ K.law (xor omega sigma) (C.right sigma))
  coupling omega := K.outputConditional C omega

theorem outputConditional_cost_le (K : ParityCouplingKernel α) (C : ComponentCoupling α)
    {r : ℝ≥0} (hK : K.Contracts r) (omega : Bool) :
    (K.outputConditional C omega).pCost 2 ≤ (r : ℝ≥0∞) ^ 2 * C.costSq := by
  rw [outputConditional, Coupling.pCost_mixture]
  unfold ComponentCoupling.costSq
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro sigma _
  calc
    (C.weight sigma : ℝ≥0∞) * (K.lift (xor omega sigma) (C.coupling sigma)).pCost 2 ≤
        (C.weight sigma : ℝ≥0∞) *
          ((r : ℝ≥0∞) ^ 2 * (C.coupling sigma).pCost 2) :=
      mul_le_mul_of_nonneg_left (hK (xor omega sigma) (C.coupling sigma)) bot_le
    _ = (r : ℝ≥0∞) ^ 2 *
        ((C.weight sigma : ℝ≥0∞) * (C.coupling sigma).pCost 2) := by
      ac_rfl

/-- Measure-level component-matched squared contraction for one complete sweep. -/
theorem costSq_fullSweep_le (K : ParityCouplingKernel α) (C : ComponentCoupling α)
    {r : ℝ≥0} (hK : K.Contracts r) :
    (K.fullSweep C).costSq ≤ (r : ℝ≥0∞) ^ 2 * C.costSq := by
  unfold ComponentCoupling.costSq fullSweep
  have hpoint (omega : Bool) :
      (K.outputConditional C omega).pCost 2 ≤ (r : ℝ≥0∞) ^ 2 * C.costSq :=
    K.outputConditional_cost_le C hK omega
  calc
    (∑ omega, (fairWeight omega : ℝ≥0∞) *
      (K.outputConditional C omega).pCost 2) ≤
        ∑ omega, (fairWeight omega : ℝ≥0∞) *
          ((r : ℝ≥0∞) ^ 2 * C.costSq) := by
            apply Finset.sum_le_sum
            intro omega _
            exact mul_le_mul_of_nonneg_left (hpoint omega) bot_le
    _ = (∑ omega, (fairWeight omega : ℝ≥0∞)) *
        ((r : ℝ≥0∞) ^ 2 * C.costSq) := by rw [Finset.sum_mul]
    _ = (r : ℝ≥0∞) ^ 2 * C.costSq := by
      have hfair : ∑ omega, (fairWeight omega : ℝ≥0∞) = 1 := by
        exact_mod_cast fairWeight_sum
      rw [hfair, one_mul]

/-- Root-mean-square form of full-sweep contraction. -/
theorem rmsCost_fullSweep_le (K : ParityCouplingKernel α) (C : ComponentCoupling α)
    {r : ℝ≥0} (hK : K.Contracts r) :
    (K.fullSweep C).rmsCost ≤ (r : ℝ≥0∞) * C.rmsCost := by
  unfold ComponentCoupling.rmsCost
  calc
    (K.fullSweep C).costSq ^ ((2 : ℝ)⁻¹) ≤
        ((r : ℝ≥0∞) ^ 2 * C.costSq) ^ ((2 : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow (K.costSq_fullSweep_le C hK) (by positivity)
    _ = (r : ℝ≥0∞) * C.costSq ^ ((2 : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg]
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      · positivity

/-- The fair-parity sweep acting on a pair of component-conditional laws. -/
def fullSweepPair (K : ParityCouplingKernel α) (L : MatchedComponentPair α) :
    MatchedComponentPair α where
  weight := fairWeight
  weight_sum := fairWeight_sum
  left omega := probabilityMixture L.weight L.weight_sum
    (fun sigma ↦ K.law (xor omega sigma) (L.left sigma))
  right omega := probabilityMixture L.weight L.weight_sum
    (fun sigma ↦ K.law (xor omega sigma) (L.right sigma))

/-- The coupling family induced at the output by conditional coupling lifts. -/
def sweepCouplingFamily (K : ParityCouplingKernel α) (L : MatchedComponentPair α)
    (π : L.CouplingFamily) : (K.fullSweepPair L).CouplingFamily :=
  fun omega ↦ K.outputConditional (L.bundleCouplings π) omega

/-- Full-kernel component-matched contraction, at the squared-cost level. -/
theorem optimalCostSq_fullSweepPair_le (K : ParityCouplingKernel α)
    (L : MatchedComponentPair α) {r : ℝ≥0} (hK : K.Contracts r) :
    (K.fullSweepPair L).optimalCostSq ≤ (r : ℝ≥0∞) ^ 2 * L.optimalCostSq := by
  unfold MatchedComponentPair.optimalCostSq
  simp only [sInf_range]
  rw [ENNReal.mul_iInf (a := (r : ℝ≥0∞) ^ 2) (by simp)]
  apply le_iInf
  intro π
  calc
    (⨅ outπ : (K.fullSweepPair L).CouplingFamily,
      ((K.fullSweepPair L).bundleCouplings outπ).costSq) ≤
        ((K.fullSweepPair L).bundleCouplings (K.sweepCouplingFamily L π)).costSq :=
      iInf_le _ _
    _ = (K.fullSweep (L.bundleCouplings π)).costSq := rfl
    _ ≤ (r : ℝ≥0∞) ^ 2 * (L.bundleCouplings π).costSq :=
      K.costSq_fullSweep_le (L.bundleCouplings π) hK

/-- Full-kernel component-matched contraction in root-mean-square form. -/
theorem wasserstein_fullSweepPair_le (K : ParityCouplingKernel α)
    (L : MatchedComponentPair α) {r : ℝ≥0} (hK : K.Contracts r) :
    (K.fullSweepPair L).wasserstein ≤ (r : ℝ≥0∞) * L.wasserstein := by
  unfold MatchedComponentPair.wasserstein
  calc
    (K.fullSweepPair L).optimalCostSq ^ ((2 : ℝ)⁻¹) ≤
        ((r : ℝ≥0∞) ^ 2 * L.optimalCostSq) ^ ((2 : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow (K.optimalCostSq_fullSweepPair_le L hK) (by positivity)
    _ = (r : ℝ≥0∞) * L.optimalCostSq ^ ((2 : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg]
      · rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      · positivity

end ParityCouplingKernel

/-- A measurable isometry used to model a deterministic left factor. -/
structure DeterministicIsometry (α : Type*) [PseudoEMetricSpace α]
    [MeasurableSpace α] where
  toFun : α → α
  measurable : Measurable toFun
  edist_eq : ∀ x y, edist (toFun x) (toFun y) = edist x y

namespace DeterministicIsometry

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [BorelSpace α] [SecondCountableTopology α]

instance : CoeFun (DeterministicIsometry α) (fun _ ↦ α → α) := ⟨toFun⟩

/-- Act on a component-matched coupling by the same deterministic factor on both sides. -/
def apply (F : DeterministicIsometry α) (C : ComponentCoupling α) :
    ComponentCoupling α := C.map F F.measurable

/-- A deterministic isometry preserves the specified squared coupling cost exactly. -/
theorem costSq_apply (F : DeterministicIsometry α) (C : ComponentCoupling α) :
    (F.apply C).costSq = C.costSq :=
  C.costSq_map_of_edist_eq F F.measurable F.edist_eq

/-- A deterministic isometry preserves the specified RMS coupling cost exactly. -/
theorem rmsCost_apply (F : DeterministicIsometry α) (C : ComponentCoupling α) :
    (F.apply C).rmsCost = C.rmsCost :=
  C.rmsCost_map_of_edist_eq F F.measurable F.edist_eq

/-- Act on both component-conditional laws. -/
def applyPair (F : DeterministicIsometry α) (L : MatchedComponentPair α) :
    MatchedComponentPair α where
  weight := L.weight
  weight_sum := L.weight_sum
  left sigma := (L.left sigma).map F.measurable.aemeasurable
  right sigma := (L.right sigma).map F.measurable.aemeasurable

/-- Push a conditional coupling family through the deterministic isometry. -/
def mapCouplingFamily (F : DeterministicIsometry α) (L : MatchedComponentPair α)
    (π : L.CouplingFamily) : (F.applyPair L).CouplingFamily :=
  fun sigma ↦ (π sigma).map F.measurable F.measurable

/-- Applying a deterministic isometry cannot increase the optimized component cost. -/
theorem optimalCostSq_applyPair_le (F : DeterministicIsometry α)
    (L : MatchedComponentPair α) :
    (F.applyPair L).optimalCostSq ≤ L.optimalCostSq := by
  unfold MatchedComponentPair.optimalCostSq
  simp only [sInf_range]
  apply le_iInf
  intro π
  calc
    (⨅ outπ : (F.applyPair L).CouplingFamily,
      ((F.applyPair L).bundleCouplings outπ).costSq) ≤
        ((F.applyPair L).bundleCouplings (F.mapCouplingFamily L π)).costSq :=
      iInf_le _ _
    _ = (L.bundleCouplings π).costSq := by
      exact ComponentCoupling.costSq_map_of_edist_eq
        (L.bundleCouplings π) F F.measurable F.edist_eq

/-- Applying a deterministic isometry cannot increase component Wasserstein distance. -/
theorem wasserstein_applyPair_le (F : DeterministicIsometry α)
    (L : MatchedComponentPair α) :
    (F.applyPair L).wasserstein ≤ L.wasserstein := by
  unfold MatchedComponentPair.wasserstein
  exact ENNReal.rpow_le_rpow (F.optimalCostSq_applyPair_le L) (by positivity)

/-- Apply the intrinsic isometry and then toggle the external determinant
label by the parity of the deterministic factor. -/
def applyPairRelabel (F : DeterministicIsometry α) (parity : Bool)
    (L : MatchedComponentPair α) : MatchedComponentPair α :=
  (F.applyPair L).relabel parity

theorem wasserstein_applyPairRelabel_le (F : DeterministicIsometry α)
    (parity : Bool) (L : MatchedComponentPair α) :
    (F.applyPairRelabel parity L).wasserstein ≤ L.wasserstein :=
  ((F.applyPair L).wasserstein_relabel_le parity).trans
    (F.wasserstein_applyPair_le L)

end DeterministicIsometry

/-- Left multiplication by a fixed orthogonal matrix, as the deterministic
isometry used between sweeps. -/
noncomputable def orthogonalLeftFactor {n : ℕ} (A : OrthogonalMatrix n) :
    DeterministicIsometry (OrthogonalMatrix n) where
  toFun X := A * X
  measurable := (continuous_const_mul A).measurable
  edist_eq := by
    intro X Y
    simp only [edist_dist]
    change ENNReal.ofReal (frobeniusDistance (A * X) (A * Y)) =
      ENNReal.ofReal (frobeniusDistance X Y)
    rw [frobeniusDistance_mul_left]

section Iteration

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [BorelSpace α] [SecondCountableTopology α]

/-- One sweep followed by the deterministic left factor scheduled at that time. -/
def sweepThenFactor (K : ParityCouplingKernel α) (F : DeterministicIsometry α)
    (C : ComponentCoupling α) : ComponentCoupling α :=
  F.apply (K.fullSweep C)

/-- One fair-parity sweep followed by a deterministic factor, on component laws. -/
def sweepPairThenFactor (K : ParityCouplingKernel α) (F : DeterministicIsometry α)
    (L : MatchedComponentPair α) : MatchedComponentPair α :=
  F.applyPair (K.fullSweepPair L)

/-- One sweep followed by a deterministic intrinsic isometry and the
corresponding toggle of the external determinant label. -/
def sweepPairThenFactorRelabel (K : ParityCouplingKernel α)
    (F : DeterministicIsometry α) (parity : Bool)
    (L : MatchedComponentPair α) : MatchedComponentPair α :=
  F.applyPairRelabel parity (K.fullSweepPair L)

theorem rmsCost_sweepThenFactor_le (K : ParityCouplingKernel α)
    (F : DeterministicIsometry α) (C : ComponentCoupling α) {r : ℝ≥0}
    (hK : K.Contracts r) :
    (sweepThenFactor K F C).rmsCost ≤ (r : ℝ≥0∞) * C.rmsCost := by
  rw [sweepThenFactor, F.rmsCost_apply]
  exact K.rmsCost_fullSweep_le C hK

theorem componentWasserstein_sweepPairThenFactor_le (K : ParityCouplingKernel α)
    (F : DeterministicIsometry α) (L : MatchedComponentPair α) {r : ℝ≥0}
    (hK : K.Contracts r) :
    (sweepPairThenFactor K F L).wasserstein ≤ (r : ℝ≥0∞) * L.wasserstein :=
  (F.wasserstein_applyPair_le (K.fullSweepPair L)).trans
    (K.wasserstein_fullSweepPair_le L hK)

theorem componentWasserstein_sweepPairThenFactorRelabel_le
    (K : ParityCouplingKernel α) (F : DeterministicIsometry α)
    (parity : Bool) (L : MatchedComponentPair α) {r : ℝ≥0}
    (hK : K.Contracts r) :
    (sweepPairThenFactorRelabel K F parity L).wasserstein ≤
      (r : ℝ≥0∞) * L.wasserstein :=
  (F.wasserstein_applyPairRelabel_le parity (K.fullSweepPair L)).trans
    (K.wasserstein_fullSweepPair_le L hK)

/-- Iteration of a time-inhomogeneous sequence of sweeps and deterministic factors. -/
def iterateSweeps (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) :
    ℕ → ComponentCoupling α → ComponentCoupling α
  | 0, C => C
  | m + 1, C => sweepThenFactor (K m) (F m) (iterateSweeps K F m C)

/-- Time-inhomogeneous iteration on component-conditional laws. -/
def iterateSweepPairs (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) :
    ℕ → MatchedComponentPair α → MatchedComponentPair α
  | 0, L => L
  | m + 1, L => sweepPairThenFactor (K m) (F m) (iterateSweepPairs K F m L)

/-- Time-inhomogeneous iteration in which every deterministic factor may also
toggle the external determinant label. -/
def iterateSweepPairsRelabel (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) (parity : ℕ → Bool) :
    ℕ → MatchedComponentPair α → MatchedComponentPair α
  | 0, L => L
  | m + 1, L => sweepPairThenFactorRelabel (K m) (F m) (parity m)
      (iterateSweepPairsRelabel K F parity m L)

/-- Every sweep contributes exactly one factor `r`, uniformly over all deterministic insertions. -/
theorem rmsCost_iterateSweeps_le (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) (C : ComponentCoupling α) (r : ℝ≥0)
    (hK : ∀ t, (K t).Contracts r) (m : ℕ) :
    (iterateSweeps K F m C).rmsCost ≤ (r : ℝ≥0∞) ^ m * C.rmsCost := by
  induction m with
  | zero => simp [iterateSweeps]
  | succ m ih =>
      calc
        (iterateSweeps K F (m + 1) C).rmsCost =
            (sweepThenFactor (K m) (F m) (iterateSweeps K F m C)).rmsCost := rfl
        _ ≤ (r : ℝ≥0∞) * (iterateSweeps K F m C).rmsCost :=
          rmsCost_sweepThenFactor_le (K m) (F m) _ (hK m)
        _ ≤ (r : ℝ≥0∞) * ((r : ℝ≥0∞) ^ m * C.rmsCost) :=
          mul_le_mul_of_nonneg_left ih bot_le
        _ = (r : ℝ≥0∞) ^ (m + 1) * C.rmsCost := by
          rw [pow_succ]
          ac_rfl

/-- Component-matched Wasserstein contraction through `m` sweeps, with arbitrary
deterministic factors inserted after the sweeps. -/
theorem componentWasserstein_iterateSweepPairs_le
    (K : ℕ → ParityCouplingKernel α) (F : ℕ → DeterministicIsometry α)
    (L : MatchedComponentPair α) (r : ℝ≥0)
    (hK : ∀ t, (K t).Contracts r) (m : ℕ) :
    (iterateSweepPairs K F m L).wasserstein ≤
      (r : ℝ≥0∞) ^ m * L.wasserstein := by
  induction m with
  | zero => simp [iterateSweepPairs]
  | succ m ih =>
      calc
        (iterateSweepPairs K F (m + 1) L).wasserstein =
            (sweepPairThenFactor (K m) (F m)
              (iterateSweepPairs K F m L)).wasserstein := rfl
        _ ≤ (r : ℝ≥0∞) * (iterateSweepPairs K F m L).wasserstein :=
          componentWasserstein_sweepPairThenFactor_le
            (K m) (F m) _ (hK m)
        _ ≤ (r : ℝ≥0∞) * ((r : ℝ≥0∞) ^ m * L.wasserstein) :=
          mul_le_mul_of_nonneg_left ih bot_le
        _ = (r : ℝ≥0∞) ^ (m + 1) * L.wasserstein := by
          rw [pow_succ]
          ac_rfl

/-- Every sweep contributes one factor `r`, while arbitrary determinant
parities of the deterministic insertions only relabel the two components. -/
theorem componentWasserstein_iterateSweepPairsRelabel_le
    (K : ℕ → ParityCouplingKernel α) (F : ℕ → DeterministicIsometry α)
    (parity : ℕ → Bool) (L : MatchedComponentPair α) (r : ℝ≥0)
    (hK : ∀ t, (K t).Contracts r) (m : ℕ) :
    (iterateSweepPairsRelabel K F parity m L).wasserstein ≤
      (r : ℝ≥0∞) ^ m * L.wasserstein := by
  induction m with
  | zero => simp [iterateSweepPairsRelabel]
  | succ m ih =>
      calc
        (iterateSweepPairsRelabel K F parity (m + 1) L).wasserstein =
            (sweepPairThenFactorRelabel (K m) (F m) (parity m)
              (iterateSweepPairsRelabel K F parity m L)).wasserstein := rfl
        _ ≤ (r : ℝ≥0∞) *
            (iterateSweepPairsRelabel K F parity m L).wasserstein :=
          componentWasserstein_sweepPairThenFactorRelabel_le
            (K m) (F m) (parity m) _ (hK m)
        _ ≤ (r : ℝ≥0∞) * ((r : ℝ≥0∞) ^ m * L.wasserstein) :=
          mul_le_mul_of_nonneg_left ih bot_le
        _ = (r : ℝ≥0∞) ^ (m + 1) * L.wasserstein := by
          rw [pow_succ]
          ac_rfl

/-- Ordinary Wasserstein distance is bounded by the iterated matched-coupling cost. -/
theorem wasserstein_iterateSweeps_le (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) (C : ComponentCoupling α) (r : ℝ≥0)
    (hK : ∀ t, (K t).Contracts r) (m : ℕ) :
    wasserstein 2 (iterateSweeps K F m C).leftMixture
      (iterateSweeps K F m C).rightMixture ≤
        (r : ℝ≥0∞) ^ m * C.rmsCost :=
  (ComponentCoupling.wasserstein_le_rmsCost _).trans
    (rmsCost_iterateSweeps_le K F C r hK m)

end Iteration

/-! ## Conversion to the manuscript's displayed constants -/

/-- Intrinsic diameter bound `Delta_n = pi sqrt(floor (n/2))`. -/
noncomputable def intrinsicDiameterBound (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (n / 2 : ℕ)

/-- Chord/intrinsic comparison factor for the normalized Frobenius metric. -/
noncomputable def normalizedComparisonFactor (n : ℕ) : ℝ :=
  Real.sqrt (2 / (n : ℝ))

/-- The nonnegative-real packaging of the exact one-sweep rate. -/
noncomputable def contractionRateNNReal (n : ℕ) : ℝ≥0 :=
  ⟨contractionRate n, contractionRate_nonneg n⟩

@[simp]
theorem coe_contractionRateNNReal (n : ℕ) :
    (contractionRateNNReal n : ℝ) = contractionRate n := rfl

theorem intrinsicDiameterBound_nonneg (n : ℕ) : 0 ≤ intrinsicDiameterBound n := by
  exact mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)

/-- The determinant-one orthogonal component has the manuscript's sharp
intrinsic diameter `pi * sqrt (floor (n / 2))`. -/
theorem orthogonalDetComponent_edist_le_intrinsicDiameterBound
    (n : ℕ) (U V : OrthogonalDetComponent n 1) :
    edist U V ≤ ENNReal.ofReal (intrinsicDiameterBound n) := by
  exact orthogonalDetComponent_edist_le_pi_sqrt_floor U V

theorem normalizedComparisonFactor_nonneg (n : ℕ) :
    0 ≤ normalizedComparisonFactor n := Real.sqrt_nonneg _

/-- The fully iterated component bound specialized to the manuscript's rate and
intrinsic diameter. -/
theorem componentWasserstein_dimensionBound
    {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (K : ℕ → ParityCouplingKernel α) (F : ℕ → DeterministicIsometry α)
    (L : MatchedComponentPair α) (n m : ℕ)
    (hK : ∀ t, (K t).Contracts (contractionRateNNReal n))
    (hinitial : L.wasserstein ≤ ENNReal.ofReal (intrinsicDiameterBound n)) :
    (iterateSweepPairs K F m L).wasserstein ≤
      (contractionRateNNReal n : ℝ≥0∞) ^ m *
        ENNReal.ofReal (intrinsicDiameterBound n) := by
  exact (componentWasserstein_iterateSweepPairs_le
    K F L (contractionRateNNReal n) hK m).trans
      (mul_le_mul_of_nonneg_left hinitial bot_le)

/-- The product of the intrinsic diameter and metric-comparison constants is
exactly `b_n`. -/
theorem comparison_mul_intrinsicDiameterBound (n : ℕ) :
    normalizedComparisonFactor n * intrinsicDiameterBound n = diameterConstant n := by
  rw [normalizedComparisonFactor, intrinsicDiameterBound, diameterConstant]
  calc
    Real.sqrt (2 / (n : ℝ)) *
        (Real.pi * Real.sqrt (n / 2 : ℕ)) =
      Real.pi * (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (n / 2 : ℕ)) := by ring
    _ = Real.pi * Real.sqrt ((2 / (n : ℝ)) * (n / 2 : ℕ)) := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ) / n)]
    _ = Real.pi * Real.sqrt ((2 : ℝ) * (n / 2 : ℕ) / n) := by
      congr 2
      ring

/-- Abstract final assembly: a component bound and the chord/intrinsic
comparison give the displayed normalized `b_n r_n^m` bound. -/
theorem normalized_bound_of_component_bound {n m : ℕ} {componentDistance normalizedW2 : ℝ}
    (hcomponent : componentDistance ≤
      intrinsicDiameterBound n * contractionRate n ^ m)
    (hcompare : normalizedW2 ≤ normalizedComparisonFactor n * componentDistance) :
    normalizedW2 ≤ diameterConstant n * contractionRate n ^ m := by
  calc
    normalizedW2 ≤ normalizedComparisonFactor n * componentDistance := hcompare
    _ ≤ normalizedComparisonFactor n *
        (intrinsicDiameterBound n * contractionRate n ^ m) :=
      mul_le_mul_of_nonneg_left hcomponent (normalizedComparisonFactor_nonneg n)
    _ = diameterConstant n * contractionRate n ^ m := by
      rw [← mul_assoc, comparison_mul_intrinsicDiameterBound]

/-- The exponential version of the displayed normalized upper bound. -/
theorem normalized_bound_le_exp {n m : ℕ} (hn : 3 ≤ n) {normalizedW2 : ℝ}
    (hbound : normalizedW2 ≤ diameterConstant n * contractionRate n ^ m) :
    normalizedW2 ≤ Real.pi * Real.exp (-(m : ℝ) / n) :=
  hbound.trans (diameter_mul_contraction_pow_le hn)

/-- Rescaling the normalized bound recovers the displayed unnormalized
Frobenius constant. -/
theorem unnormalized_bound_of_normalized {n m : ℕ} (hn : 1 ≤ n)
    {normalizedW2 frobeniusW2 : ℝ}
    (hscale : frobeniusW2 = Real.sqrt n * normalizedW2)
    (hbound : normalizedW2 ≤ diameterConstant n * contractionRate n ^ m) :
    frobeniusW2 ≤
      Real.pi * Real.sqrt (2 * (n / 2 : ℕ)) * contractionRate n ^ m := by
  rw [hscale]
  calc
    Real.sqrt n * normalizedW2 ≤
        Real.sqrt n * (diameterConstant n * contractionRate n ^ m) :=
      mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
    _ = Real.pi * Real.sqrt (2 * (n / 2 : ℕ)) * contractionRate n ^ m := by
      rw [← mul_assoc, sqrt_mul_diameterConstant hn]

end
end RotationMixing

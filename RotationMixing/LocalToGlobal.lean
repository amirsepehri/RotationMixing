import RotationMixing.Transport

/-!
# Transport gluing and local-to-global contraction

This module supplies two unconditional pieces of the upper-bound argument.

* Standard-Borel disintegration glues two probability couplings. Minkowski's
  inequality on the glued law proves the triangle inequality for the project's
  extended-valued quadratic Wasserstein distance.
* A finite-chain argument globalizes a local point-law bound. This layer is
  deliberately independent of topology on the state space: its edge length is
  an arbitrary `ℝ≥0`-valued function, so an intrinsic distance defined by an
  algebraic infimum over finite exponential chains can be used directly.

Both exact and epsilon-geodesic chain hypotheses are provided. The sharp
`r + o(1)` result follows by taking elementary one-sided limits in `ℝ≥0`.
-/

open MeasureTheory Set Filter
open ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace RotationMixing

universe u v w

noncomputable section

namespace Coupling

variable {α : Type u} {β : Type v} {γ : Type w}
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
  {ξ : ProbabilityMeasure γ}

/-- Reverse the coordinates of a coupling. -/
def swap (π : Coupling μ ν) : Coupling ν μ where
  joint := π.joint.map measurable_swap.aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst measurable_swap]
    change Measure.map Prod.snd (π.joint : Measure (α × β)) = (ν : Measure β)
    exact π.map_snd_toMeasure
  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd measurable_swap]
    change Measure.map Prod.fst (π.joint : Measure (α × β)) = (μ : Measure α)
    exact π.map_fst_toMeasure

variable [StandardBorelSpace α] [StandardBorelSpace γ] [Nonempty α] [Nonempty γ]

/-- The disintegration gluing base, with coordinates `(middle, left, right)`. -/
def gluingBase (π : Coupling μ ν) (η : Coupling ν ξ) :
    ProbabilityMeasure (β × (α × γ)) :=
  let κ : Kernel β α := ((π.swap).joint : Measure (β × α)).condKernel
  let etaK : Kernel β γ := (η.joint : Measure (β × γ)).condKernel
  ⟨(ν : Measure β) ⊗ₘ (κ ×ₖ etaK), by infer_instance⟩

/-- Glue two couplings over their common marginal. -/
def glue (π : Coupling μ ν) (η : Coupling ν ξ) : Coupling μ ξ where
  joint := (gluingBase π η).map measurable_snd.aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst measurable_snd]
    change Measure.map (fun q : β × (α × γ) => q.2.1)
      (gluingBase π η : Measure (β × (α × γ))) = (μ : Measure α)
    simp only [gluingBase, ProbabilityMeasure.coe_mk]
    rw [show (fun q : β × (α × γ) => q.2.1) = Prod.fst ∘ Prod.snd by rfl]
    rw [← Measure.map_map measurable_fst measurable_snd]
    change Measure.map Prod.fst
      (((ν : Measure β) ⊗ₘ
        ((((π.swap).joint : Measure (β × α)).condKernel) ×ₖ
          ((η.joint : Measure (β × γ)).condKernel))).snd) = (μ : Measure α)
    rw [Measure.snd_compProd]
    rw [Measure.map_comp _ _ measurable_fst]
    rw [← Kernel.fst_eq]
    rw [Kernel.fst_prod]
    rw [← π.swap.map_fst_toMeasure]
    rw [← Measure.snd_compProd]
    change ((((π.swap).joint : Measure (β × α)).fst ⊗ₘ
      ((π.swap).joint : Measure (β × α)).condKernel).snd) = (μ : Measure α)
    rw [((π.swap).joint : Measure (β × α)).disintegrate
      ((π.swap).joint : Measure (β × α)).condKernel]
    exact π.swap.map_snd_toMeasure
  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd measurable_snd]
    change Measure.map (fun q : β × (α × γ) => q.2.2)
      (gluingBase π η : Measure (β × (α × γ))) = (ξ : Measure γ)
    simp only [gluingBase, ProbabilityMeasure.coe_mk]
    rw [show (fun q : β × (α × γ) => q.2.2) = Prod.snd ∘ Prod.snd by rfl]
    rw [← Measure.map_map measurable_snd measurable_snd]
    change Measure.map Prod.snd
      (((ν : Measure β) ⊗ₘ
        ((((π.swap).joint : Measure (β × α)).condKernel) ×ₖ
          ((η.joint : Measure (β × γ)).condKernel))).snd) = (ξ : Measure γ)
    rw [Measure.snd_compProd]
    rw [Measure.map_comp _ _ measurable_snd]
    rw [← Kernel.snd_eq]
    rw [Kernel.snd_prod]
    rw [← η.map_fst_toMeasure]
    rw [← Measure.snd_compProd]
    change (((η.joint : Measure (β × γ)).fst ⊗ₘ
      (η.joint : Measure (β × γ)).condKernel).snd) = (ξ : Measure γ)
    rw [(η.joint : Measure (β × γ)).disintegrate
      (η.joint : Measure (β × γ)).condKernel]
    exact η.map_snd_toMeasure

/-- The `(middle, left)` marginal of the gluing base is the reversed first coupling. -/
theorem map_middleLeft_gluingBase (π : Coupling μ ν) (η : Coupling ν ξ) :
    Measure.map (fun q : β × (α × γ) => (q.1, q.2.1))
      (gluingBase π η : Measure (β × (α × γ))) =
      (π.swap.joint : Measure (β × α)) := by
  simp only [gluingBase, ProbabilityMeasure.coe_mk]
  change Measure.map (Prod.map id Prod.fst)
    ((ν : Measure β) ⊗ₘ
      ((((π.swap).joint : Measure (β × α)).condKernel) ×ₖ
        ((η.joint : Measure (β × γ)).condKernel))) = _
  rw [← Measure.compProd_map measurable_fst]
  rw [← Kernel.fst_eq, Kernel.fst_prod]
  rw [← π.swap.map_fst_toMeasure]
  exact ((π.swap).joint : Measure (β × α)).disintegrate
    ((π.swap).joint : Measure (β × α)).condKernel

/-- The `(middle, right)` marginal of the gluing base is the second coupling. -/
theorem map_middleRight_gluingBase (π : Coupling μ ν) (η : Coupling ν ξ) :
    Measure.map (fun q : β × (α × γ) => (q.1, q.2.2))
      (gluingBase π η : Measure (β × (α × γ))) =
      (η.joint : Measure (β × γ)) := by
  simp only [gluingBase, ProbabilityMeasure.coe_mk]
  change Measure.map (Prod.map id Prod.snd)
    ((ν : Measure β) ⊗ₘ
      ((((π.swap).joint : Measure (β × α)).condKernel) ×ₖ
        ((η.joint : Measure (β × γ)).condKernel))) = _
  rw [← Measure.compProd_map measurable_snd]
  rw [← Kernel.snd_eq, Kernel.snd_prod]
  rw [← η.map_fst_toMeasure]
  exact (η.joint : Measure (β × γ)).disintegrate
    (η.joint : Measure (β × γ)).condKernel

/-- The `(left, middle)` marginal of the gluing base is the first coupling. -/
theorem map_leftMiddle_gluingBase (π : Coupling μ ν) (η : Coupling ν ξ) :
    Measure.map (fun q : β × (α × γ) => (q.2.1, q.1))
      (gluingBase π η : Measure (β × (α × γ))) =
      (π.joint : Measure (α × β)) := by
  let f : β × (α × γ) → β × α := fun q => (q.1, q.2.1)
  have hf : Measurable f :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  calc
    Measure.map (fun q : β × (α × γ) => (q.2.1, q.1))
        (gluingBase π η : Measure (β × (α × γ))) =
        Measure.map Prod.swap (Measure.map f (gluingBase π η : Measure _)) := by
          rw [show (fun q : β × (α × γ) => (q.2.1, q.1)) =
            Prod.swap ∘ f by funext q; rfl]
          exact (Measure.map_map
            (μ := (gluingBase π η : Measure (β × (α × γ))))
            measurable_swap hf).symm
    _ = Measure.map Prod.swap (π.swap.joint : Measure (β × α)) := by
      rw [show Measure.map f (gluingBase π η : Measure (β × (α × γ))) =
          (π.swap.joint : Measure (β × α)) by
        simpa only [f] using map_middleLeft_gluingBase π η]
    _ = (π.joint : Measure (α × β)) := by
      simp only [swap, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map measurable_swap measurable_swap]
      rw [show Prod.swap ∘ Prod.swap = id by funext q; simp]
      exact Measure.map_id

end Coupling

namespace Coupling

variable {X : Type u} [PseudoEMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]
  {μ ν ξ : ProbabilityMeasure X}

/-- The left--middle squared-distance moment of the gluing base is the cost of
the first coupling. -/
theorem lintegral_leftMiddle_gluingBase (π : Coupling μ ν) (η : Coupling ν ξ) :
    (∫⁻ q : X × (X × X), edist q.2.1 q.1 ^ 2
      ∂(gluingBase π η : Measure (X × (X × X)))) = π.pCost 2 := by
  rw [Coupling.pCost]
  rw [← map_leftMiddle_gluingBase π η]
  rw [lintegral_map]
  · exact (measurable_edist.comp (measurable_fst.prodMk measurable_snd)).pow_const 2
  · exact (measurable_fst.comp measurable_snd).prodMk measurable_fst

/-- The middle--right squared-distance moment of the gluing base is the cost of
the second coupling. -/
theorem lintegral_middleRight_gluingBase (π : Coupling μ ν) (η : Coupling ν ξ) :
    (∫⁻ q : X × (X × X), edist q.1 q.2.2 ^ 2
      ∂(gluingBase π η : Measure (X × (X × X)))) = η.pCost 2 := by
  rw [Coupling.pCost]
  rw [← map_middleRight_gluingBase π η]
  rw [lintegral_map]
  · exact (measurable_edist.comp (measurable_fst.prodMk measurable_snd)).pow_const 2
  · exact measurable_fst.prodMk (measurable_snd.comp measurable_snd)

/-- Minkowski's inequality on the disintegrated gluing proves the root-cost
triangle inequality for any two prescribed couplings. -/
theorem pCost_glue_rpow_le (π : Coupling μ ν) (η : Coupling ν ξ) :
    ((glue π η).pCost 2) ^ ((2 : ℝ)⁻¹) ≤
      (π.pCost 2) ^ ((2 : ℝ)⁻¹) + (η.pCost 2) ^ ((2 : ℝ)⁻¹) := by
  let base : Measure (X × (X × X)) := gluingBase π η
  let f : X × (X × X) → ℝ≥0∞ := fun q => edist q.2.1 q.1
  let g : X × (X × X) → ℝ≥0∞ := fun q => edist q.1 q.2.2
  have hf : AEMeasurable f base :=
    (measurable_edist.comp
      ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).aemeasurable
  have hg : AEMeasurable g base :=
    (measurable_edist.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).aemeasurable
  have hpoint : ∀ q : X × (X × X), edist q.2.1 q.2.2 ≤ f q + g q := by
    intro q
    simpa only [f, g] using edist_triangle q.2.1 q.1 q.2.2
  have hpow :
      (∫⁻ q, edist q.2.1 q.2.2 ^ (2 : ℝ) ∂base) ^ ((2 : ℝ)⁻¹) ≤
        (∫⁻ q, (f q + g q) ^ (2 : ℝ) ∂base) ^ ((2 : ℝ)⁻¹) := by
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono fun q => ENNReal.rpow_le_rpow (hpoint q) (by positivity)
  have hmink := ENNReal.lintegral_Lp_add_le hf hg (by norm_num : (1 : ℝ) ≤ 2)
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ 2
      ∂Measure.map Prod.snd (gluingBase π η : Measure (X × (X × X)))) ^
        ((2 : ℝ)⁻¹) ≤ _
  rw [lintegral_map]
  · change (∫⁻ q, edist q.2.1 q.2.2 ^ 2 ∂base) ^ ((2 : ℝ)⁻¹) ≤ _
    calc
      (∫⁻ q, edist q.2.1 q.2.2 ^ 2 ∂base) ^ ((2 : ℝ)⁻¹) ≤
          (∫⁻ q, (f q + g q) ^ 2 ∂base) ^ ((2 : ℝ)⁻¹) := by
        simpa only [ENNReal.rpow_two] using hpow
      _ ≤ (∫⁻ q, f q ^ 2 ∂base) ^ ((2 : ℝ)⁻¹) +
          (∫⁻ q, g q ^ 2 ∂base) ^ ((2 : ℝ)⁻¹) := by
        simpa only [ENNReal.rpow_two, one_div, Pi.add_apply] using hmink
      _ = (π.pCost 2) ^ ((2 : ℝ)⁻¹) + (η.pCost 2) ^ ((2 : ℝ)⁻¹) := by
        rw [show (∫⁻ q, f q ^ 2 ∂base) = π.pCost 2 by
          simpa only [f, base] using lintegral_leftMiddle_gluingBase π η]
        rw [show (∫⁻ q, g q ^ 2 ∂base) = η.pCost 2 by
          simpa only [g, base] using lintegral_middleRight_gluingBase π η]
  · exact (measurable_edist.comp (measurable_fst.prodMk measurable_snd)).pow_const 2
  · exact measurable_snd

end Coupling

section WassersteinTriangle

variable {X : Type u} [PseudoEMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]
  {μ ν ξ : ProbabilityMeasure X}

omit [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] in
/-- `W₂` is equivalently the infimum of the root costs of individual couplings. -/
theorem wasserstein_two_eq_iInf_rpow_pCost :
    wasserstein 2 μ ν =
      ⨅ π : Coupling μ ν, (π.pCost 2) ^ ((2 : ℝ)⁻¹) := by
  apply le_antisymm
  · exact le_iInf fun π => wasserstein_le_of_coupling 2 (by norm_num) π
  · apply le_wasserstein_of_cost_le 2 (by norm_num)
    intro π
    calc
      (⨅ η : Coupling μ ν, (η.pCost 2) ^ ((2 : ℝ)⁻¹)) ^ 2 ≤
          ((π.pCost 2) ^ ((2 : ℝ)⁻¹)) ^ 2 :=
        pow_le_pow_left' (iInf_le _ π) 2
      _ = π.pCost 2 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

/-- Triangle inequality for the project's extended-valued `W₂`.  The proof
uses standard-Borel disintegration to glue arbitrary couplings and therefore
does not require existence of optimal couplings. -/
theorem wasserstein_two_triangle :
    wasserstein 2 μ ξ ≤ wasserstein 2 μ ν + wasserstein 2 ν ξ := by
  rw [wasserstein_two_eq_iInf_rpow_pCost (μ := μ) (ν := ν)]
  rw [wasserstein_two_eq_iInf_rpow_pCost (μ := ν) (ν := ξ)]
  apply ENNReal.le_iInf_add_iInf
  intro π η
  exact (wasserstein_le_of_coupling 2 (by norm_num) (Coupling.glue π η)).trans
    (Coupling.pCost_glue_rpow_le π η)

end WassersteinTriangle

namespace LocalToGlobal

universe uP

/-- A finite chain from `x` to `y`.  Values of `point` beyond `steps` are
irrelevant; using a total sequence keeps successor indexing elementary. -/
structure Chain {X : Type u} (x y : X) where
  steps : ℕ
  point : ℕ → X
  start : point 0 = x
  finish : point steps = y

namespace Chain

variable {X : Type u} {x y : X}

/-- Length of a finite chain for an arbitrary nonnegative edge length. -/
def length (P : Chain x y) (d : X → X → ℝ≥0) : ℝ≥0 :=
  ∑ i ∈ Finset.range P.steps, d (P.point i) (P.point (i + 1))

/-- Every edge of the chain is at most `δ`. -/
def MeshLE (P : Chain x y) (d : X → X → ℝ≥0) (δ : ℝ≥0) : Prop :=
  ∀ i < P.steps, d (P.point i) (P.point (i + 1)) ≤ δ

end Chain

/-- Exact finite-chain form of the geodesic property.  It is deliberately
cost-parametric: `d` need not come from an installed metric or topology. -/
def ExactChainable {X : Type u} (d : X → X → ℝ≥0) : Prop :=
  ∀ x y (δ : ℝ≥0), 0 < δ → ∃ P : Chain x y,
    P.MeshLE d δ ∧ P.length d ≤ d x y

/-- Epsilon-geodesic finite-chain property.  The accumulated edge length may
exceed the endpoint cost by an arbitrary positive `η`. -/
def EpsilonChainable {X : Type u} (d : X → X → ℝ≥0) : Prop :=
  ∀ x y (δ η : ℝ≥0), 0 < δ → 0 < η → ∃ P : Chain x y,
    P.MeshLE d δ ∧ P.length d ≤ d x y + η

theorem ExactChainable.epsilonChainable {X : Type u} {d : X → X → ℝ≥0}
    (h : ExactChainable d) : EpsilonChainable d := by
  intro x y δ η hδ _
  obtain ⟨P, hmesh, hlength⟩ := h x y δ hδ
  exact ⟨P, hmesh, hlength.trans (le_add_right le_rfl)⟩

/-- Triangle iteration along a finite sequence for an arbitrary extended-valued
law discrepancy. -/
theorem triangle_along_sequence {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P)
    (hself : ∀ a, Δ a a = 0)
    (htriangle : ∀ a b c, Δ a c ≤ Δ a b + Δ b c)
    (z : ℕ → X) (n : ℕ) :
    Δ (law (z 0)) (law (z n)) ≤
      ∑ i ∈ Finset.range n, Δ (law (z i)) (law (z (i + 1))) := by
  induction n with
  | zero => simp [hself]
  | succ n ih =>
      calc
        Δ (law (z 0)) (law (z (n + 1))) ≤
            Δ (law (z 0)) (law (z n)) + Δ (law (z n)) (law (z (n + 1))) :=
          htriangle _ _ _
        _ ≤ (∑ i ∈ Finset.range n, Δ (law (z i)) (law (z (i + 1)))) +
            Δ (law (z n)) (law (z (n + 1))) := add_le_add ih le_rfl
        _ = ∑ i ∈ Finset.range (n + 1),
            Δ (law (z i)) (law (z (i + 1))) := by
          rw [Finset.sum_range_succ]

/-- A local Lipschitz bound summed along one finite chain. -/
theorem bound_along_chain {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P) (d : X → X → ℝ≥0)
    (hself : ∀ a, Δ a a = 0)
    (htriangle : ∀ a b c, Δ a c ≤ Δ a b + Δ b c)
    {x y : X} (C : Chain x y) (δ c : ℝ≥0)
    (hlocal : ∀ a b, d a b ≤ δ →
      Δ (law a) (law b) ≤ ((c * d a b : ℝ≥0) : ℝ≥0∞))
    (hmesh : C.MeshLE d δ) :
    Δ (law x) (law y) ≤ ((c * C.length d : ℝ≥0) : ℝ≥0∞) := by
  calc
    Δ (law x) (law y) = Δ (law (C.point 0)) (law (C.point C.steps)) := by
      rw [C.start, C.finish]
    _ ≤
        ∑ i ∈ Finset.range C.steps,
          Δ (law (C.point i)) (law (C.point (i + 1))) :=
      triangle_along_sequence Δ law hself htriangle C.point C.steps
    _ ≤ ∑ i ∈ Finset.range C.steps,
        ((c * d (C.point i) (C.point (i + 1)) : ℝ≥0) : ℝ≥0∞) := by
      apply Finset.sum_le_sum
      intro i hi
      exact hlocal _ _ (hmesh i (Finset.mem_range.1 hi))
    _ = ((c * C.length d : ℝ≥0) : ℝ≥0∞) := by
      simp only [Chain.length, ENNReal.coe_mul, ENNReal.ofNNReal_finsetSum]
      rw [Finset.mul_sum]

/-- On an exactly chainable cost space, a bound valid below one positive scale
already globalizes with the same coefficient. -/
theorem global_of_exactChains_at_scale {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P) (d : X → X → ℝ≥0)
    (hself : ∀ a, Δ a a = 0)
    (htriangle : ∀ a b c, Δ a c ≤ Δ a b + Δ b c)
    (hchains : ExactChainable d) (δ c : ℝ≥0) (hδ : 0 < δ)
    (hlocal : ∀ a b, d a b ≤ δ →
      Δ (law a) (law b) ≤ ((c * d a b : ℝ≥0) : ℝ≥0∞))
    (x y : X) :
    Δ (law x) (law y) ≤ ((c * d x y : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨C, hmesh, hlength⟩ := hchains x y δ hδ
  exact (bound_along_chain Δ law d hself htriangle C δ c hlocal hmesh).trans
    (ENNReal.coe_le_coe.2 (by gcongr))

/-- Epsilon chains give the same exact global bound: first sum on a chain of
length at most `d x y + η`, then let `η ↓ 0`. -/
theorem global_of_epsilonChains_at_scale {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P) (d : X → X → ℝ≥0)
    (hself : ∀ a, Δ a a = 0)
    (htriangle : ∀ a b c, Δ a c ≤ Δ a b + Δ b c)
    (hchains : EpsilonChainable d) (δ c : ℝ≥0) (hδ : 0 < δ)
    (hlocal : ∀ a b, d a b ≤ δ →
      Δ (law a) (law b) ≤ ((c * d a b : ℝ≥0) : ℝ≥0∞))
    (x y : X) :
    Δ (law x) (law y) ≤ ((c * d x y : ℝ≥0) : ℝ≥0∞) := by
  let F : ℝ≥0 → ℝ≥0∞ := fun η => ((c * (d x y + η) : ℝ≥0) : ℝ≥0∞)
  have hF : Tendsto F (𝓝[>] (0 : ℝ≥0))
      (𝓝 (((c * d x y : ℝ≥0) : ℝ≥0∞))) := by
    apply Filter.Tendsto.mono_left _ inf_le_left
    have hcont : Continuous F := by
      dsimp only [F]
      fun_prop
    simpa only [ContinuousAt, F, add_zero] using
      hcont.continuousAt (x := (0 : ℝ≥0))
  apply ge_of_tendsto hF
  filter_upwards [self_mem_nhdsWithin] with η hη
  obtain ⟨C, hmesh, hlength⟩ := hchains x y δ η hδ hη
  exact (bound_along_chain Δ law d hself htriangle C δ c hlocal hmesh).trans
    (ENNReal.coe_le_coe.2 (by gcongr))

/-- Quantified `o(1)` form of a local Lipschitz estimate. -/
def LocallyLipschitzUpTo {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P) (d : X → X → ℝ≥0)
    (r : ℝ≥0) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧
    ∀ x y, d x y ≤ δ →
      Δ (law x) (law y) ≤ ((((r + ε) * d x y : ℝ≥0)) : ℝ≥0∞)

/-- An `r + o(1)` local estimate globalizes with the sharp coefficient `r`
on an exactly chainable cost space. -/
theorem global_of_exactChains_of_locallyLipschitzUpTo
    {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P) (d : X → X → ℝ≥0)
    (hself : ∀ a, Δ a a = 0)
    (htriangle : ∀ a b c, Δ a c ≤ Δ a b + Δ b c)
    (hchains : ExactChainable d) (r : ℝ≥0)
    (hlocal : LocallyLipschitzUpTo Δ law d r)
    (x y : X) :
    Δ (law x) (law y) ≤ (((r * d x y : ℝ≥0)) : ℝ≥0∞) := by
  let F : ℝ≥0 → ℝ≥0∞ := fun ε => ((((r + ε) * d x y : ℝ≥0)) : ℝ≥0∞)
  have hF : Tendsto F (𝓝[>] (0 : ℝ≥0))
      (𝓝 (((r * d x y : ℝ≥0) : ℝ≥0∞))) := by
    apply Filter.Tendsto.mono_left _ inf_le_left
    have hcont : Continuous F := by
      dsimp only [F]
      fun_prop
    simpa only [ContinuousAt, F, add_zero] using
      hcont.continuousAt (x := (0 : ℝ≥0))
  apply ge_of_tendsto hF
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hlocal ε hε
  exact global_of_exactChains_at_scale Δ law d hself htriangle hchains
    δ (r + ε) hδ hsmall x y

/-- The epsilon-chain version of the sharp local-to-global theorem. -/
theorem global_of_epsilonChains_of_locallyLipschitzUpTo
    {X : Type u} {P : Type uP}
    (Δ : P → P → ℝ≥0∞) (law : X → P) (d : X → X → ℝ≥0)
    (hself : ∀ a, Δ a a = 0)
    (htriangle : ∀ a b c, Δ a c ≤ Δ a b + Δ b c)
    (hchains : EpsilonChainable d) (r : ℝ≥0)
    (hlocal : LocallyLipschitzUpTo Δ law d r)
    (x y : X) :
    Δ (law x) (law y) ≤ (((r * d x y : ℝ≥0)) : ℝ≥0∞) := by
  let F : ℝ≥0 → ℝ≥0∞ := fun ε => ((((r + ε) * d x y : ℝ≥0)) : ℝ≥0∞)
  have hF : Tendsto F (𝓝[>] (0 : ℝ≥0))
      (𝓝 (((r * d x y : ℝ≥0) : ℝ≥0∞))) := by
    apply Filter.Tendsto.mono_left _ inf_le_left
    have hcont : Continuous F := by
      dsimp only [F]
      fun_prop
    simpa only [ContinuousAt, F, add_zero] using
      hcont.continuousAt (x := (0 : ℝ≥0))
  apply ge_of_tendsto hF
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hlocal ε hε
  exact global_of_epsilonChains_at_scale Δ law d hself htriangle hchains
    δ (r + ε) hδ hsmall x y

section WassersteinPointLaws

variable {X : Type u} {Y : Type v}
  [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [StandardBorelSpace Y] [Nonempty Y]

/-- Pointwise laws associated with a Markov kernel. -/
def kernelPointLaw [MeasurableSpace X] (K : Kernel X Y) [IsMarkovKernel K]
    (x : X) : ProbabilityMeasure Y :=
  ⟨K x, by infer_instance⟩

/-- Concrete `W₂` specialization of the sharp exact-chain theorem. -/
theorem wassersteinTwo_global_of_exactChains
    (law : X → ProbabilityMeasure Y) (d : X → X → ℝ≥0)
    (hchains : ExactChainable d) (r : ℝ≥0)
    (hlocal : LocallyLipschitzUpTo (wasserstein 2) law d r)
    (x y : X) :
    wasserstein 2 (law x) (law y) ≤
      (((r * d x y : ℝ≥0)) : ℝ≥0∞) := by
  exact global_of_exactChains_of_locallyLipschitzUpTo
    (wasserstein 2) law d
    (fun μ => wasserstein_self (by norm_num) μ)
    (fun μ ν ξ => wasserstein_two_triangle (μ := μ) (ν := ν) (ξ := ξ))
    hchains r hlocal x y

/-- Concrete `W₂` specialization for epsilon-geodesic chains. -/
theorem wassersteinTwo_global_of_epsilonChains
    (law : X → ProbabilityMeasure Y) (d : X → X → ℝ≥0)
    (hchains : EpsilonChainable d) (r : ℝ≥0)
    (hlocal : LocallyLipschitzUpTo (wasserstein 2) law d r)
    (x y : X) :
    wasserstein 2 (law x) (law y) ≤
      (((r * d x y : ℝ≥0)) : ℝ≥0∞) := by
  exact global_of_epsilonChains_of_locallyLipschitzUpTo
    (wasserstein 2) law d
    (fun μ => wasserstein_self (by norm_num) μ)
    (fun μ ν ξ => wasserstein_two_triangle (μ := μ) (ν := ν) (ξ := ξ))
    hchains r hlocal x y

/-- Markov-kernel point-law form of the exact-chain local-to-global theorem. -/
theorem kernelPointLaw_wassersteinTwo_global_of_exactChains
    [MeasurableSpace X] (K : Kernel X Y) [IsMarkovKernel K]
    (d : X → X → ℝ≥0) (hchains : ExactChainable d) (r : ℝ≥0)
    (hlocal : LocallyLipschitzUpTo (wasserstein 2) (kernelPointLaw K) d r)
    (x y : X) :
    wasserstein 2 (kernelPointLaw K x) (kernelPointLaw K y) ≤
      (((r * d x y : ℝ≥0)) : ℝ≥0∞) := by
  exact wassersteinTwo_global_of_exactChains (kernelPointLaw K) d
    hchains r hlocal x y

/-- Markov-kernel point-law form for epsilon-geodesic chains. -/
theorem kernelPointLaw_wassersteinTwo_global_of_epsilonChains
    [MeasurableSpace X] (K : Kernel X Y) [IsMarkovKernel K]
    (d : X → X → ℝ≥0) (hchains : EpsilonChainable d) (r : ℝ≥0)
    (hlocal : LocallyLipschitzUpTo (wasserstein 2) (kernelPointLaw K) d r)
    (x y : X) :
    wasserstein 2 (kernelPointLaw K x) (kernelPointLaw K y) ≤
      (((r * d x y : ℝ≥0)) : ℝ≥0∞) := by
  exact wassersteinTwo_global_of_epsilonChains (kernelPointLaw K) d
    hchains r hlocal x y

end WassersteinPointLaws

end LocalToGlobal

end
end RotationMixing

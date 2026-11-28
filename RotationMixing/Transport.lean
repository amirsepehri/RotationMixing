import Mathlib

/-!
# Couplings and Wasserstein costs

This file supplies a small, assumption-light transport layer.  Costs take values in
`ℝ≥0∞`, so neither boundedness nor finite-moment hypotheses are built into the definitions.
For a natural exponent `p`, `optimalCost p μ ν` is the infimum of the `p`-th moments of
the extended distance over all couplings, and `wasserstein p μ ν` is its `p`-th root.

The definition is meaningful for `p = 0`, although the usual Wasserstein interpretation
and the root/cost comparison lemmas below assume `0 < p`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace RotationMixing

universe u v w x

/-- A probability coupling of `μ` and `ν`, bundled with proofs of its two marginals. -/
structure Coupling {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) where
  /-- The joint probability measure. -/
  joint : ProbabilityMeasure (α × β)
  /-- The first marginal is `μ`. -/
  map_fst : joint.map measurable_fst.aemeasurable = μ
  /-- The second marginal is `ν`. -/
  map_snd : joint.map measurable_snd.aemeasurable = ν

namespace Coupling

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
  {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}

/-- The independent (product) coupling. -/
noncomputable def product (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    Coupling μ ν where
  joint := μ.prod ν
  map_fst := ProbabilityMeasure.map_fst_prod μ ν
  map_snd := ProbabilityMeasure.map_snd_prod μ ν

/-- Couplings always exist: the independent coupling is a canonical witness. -/
instance instNonempty : Nonempty (Coupling μ ν) :=
  ⟨product μ ν⟩

theorem nonempty (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    Nonempty (Coupling μ ν) :=
  ⟨product μ ν⟩

@[simp] theorem product_joint (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    (product μ ν).joint = μ.prod ν := rfl

@[simp] theorem map_fst_toMeasure (π : Coupling μ ν) :
    Measure.map Prod.fst (π.joint : Measure (α × β)) = (μ : Measure α) := by
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg ProbabilityMeasure.toMeasure π.map_fst

@[simp] theorem map_snd_toMeasure (π : Coupling μ ν) :
    Measure.map Prod.snd (π.joint : Measure (α × β)) = (ν : Measure β) := by
  simpa only [ProbabilityMeasure.toMeasure_map] using
    congrArg ProbabilityMeasure.toMeasure π.map_snd

/-- The diagonal coupling of a probability measure with itself. -/
noncomputable def diagonal (μ : ProbabilityMeasure α) : Coupling μ μ := by
  let diag : α → α × α := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  refine
    { joint := μ.map hdiag.aemeasurable
      map_fst := ?_
      map_snd := ?_ }
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst hdiag]
    rw [show Prod.fst ∘ diag = id by rfl, Measure.map_id]
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd hdiag]
    rw [show Prod.snd ∘ diag = id by rfl, Measure.map_id]

/-- Push a coupling forward by a pair of measurable maps. -/
noncomputable def map {γ : Type w} {δ : Type x} [MeasurableSpace γ] [MeasurableSpace δ]
    (π : Coupling μ ν) {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g) :
    Coupling (μ.map hf.aemeasurable) (ν.map hg.aemeasurable) where
  joint := π.joint.map (hf.prodMap hg).aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst (hf.prodMap hg)]
    rw [show Prod.fst ∘ Prod.map f g = f ∘ Prod.fst by rfl]
    rw [← Measure.map_map hf measurable_fst]
    have hπ := congrArg ProbabilityMeasure.toMeasure π.map_fst
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (Measure.map f) hπ
  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd (hf.prodMap hg)]
    rw [show Prod.snd ∘ Prod.map f g = g ∘ Prod.snd by rfl]
    rw [← Measure.map_map hg measurable_snd]
    have hπ := congrArg ProbabilityMeasure.toMeasure π.map_snd
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg (Measure.map g) hπ

end Coupling

section GeneralCost

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]
  {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}

/-- The expected value of a general extended-nonnegative cost under a coupling.  Measurability
is not needed to form the lower integral; the pushforward theorem below records it where needed. -/
noncomputable def Coupling.cost (π : Coupling μ ν) (c : α × β → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, c z ∂(π.joint : Measure (α × β))

/-- The infimum of a general cost over all couplings. -/
noncomputable def optimalCostOf (c : α × β → ℝ≥0∞)
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) : ℝ≥0∞ :=
  sInf (range fun π : Coupling μ ν ↦ π.cost c)

/-- Any coupling gives an upper bound on the optimal value of a general cost. -/
theorem optimalCostOf_le_cost (c : α × β → ℝ≥0∞) (π : Coupling μ ν) :
    optimalCostOf c μ ν ≤ π.cost c := by
  exact sInf_le ⟨π, rfl⟩

/-- A bound valid for every coupling is a lower bound on the optimal value. -/
theorem le_optimalCostOf (c : α × β → ℝ≥0∞) {a : ℝ≥0∞}
    (h : ∀ π : Coupling μ ν, a ≤ π.cost c) :
    a ≤ optimalCostOf c μ ν := by
  apply le_sInf
  rintro _ ⟨π, rfl⟩
  exact h π

theorem optimalCostOf_nonneg (c : α × β → ℝ≥0∞) :
    0 ≤ optimalCostOf c μ ν :=
  bot_le

/-- Pointwise larger costs have larger cost under a fixed coupling. -/
theorem Coupling.cost_mono (π : Coupling μ ν) {c d : α × β → ℝ≥0∞}
    (h : ∀ z, c z ≤ d z) : π.cost c ≤ π.cost d := by
  exact lintegral_mono h

/-- Pointwise larger costs have larger optimal values. -/
theorem optimalCostOf_mono {c d : α × β → ℝ≥0∞} (h : ∀ z, c z ≤ d z) :
    optimalCostOf c μ ν ≤ optimalCostOf d μ ν := by
  apply le_optimalCostOf d
  intro π
  exact (optimalCostOf_le_cost c π).trans (π.cost_mono h)

/-- General costs pull back along the pair of maps used to push a coupling forward. -/
theorem Coupling.cost_map {γ : Type w} {δ : Type x}
    [MeasurableSpace γ] [MeasurableSpace δ] (π : Coupling μ ν)
    {f : α → γ} {g : β → δ} (hf : Measurable f) (hg : Measurable g)
    (c : γ × δ → ℝ≥0∞) (hc : Measurable c) :
    (π.map hf hg).cost c = π.cost (c ∘ Prod.map f g) := by
  rw [Coupling.cost, Coupling.cost]
  change (∫⁻ z, c z ∂Measure.map (Prod.map f g) (π.joint : Measure (α × β))) = _
  exact lintegral_map hc (hf.prodMap hg)

end GeneralCost

section Cost

variable {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
  (p : ℕ) {μ ν : ProbabilityMeasure α}

/-- The `p`-th transport moment of a coupling. -/
noncomputable def Coupling.pCost (π : Coupling μ ν) : ℝ≥0∞ :=
  ∫⁻ z, edist z.1 z.2 ^ p ∂(π.joint : Measure (α × α))

/-- The optimal `p`-th transport moment. -/
noncomputable def optimalCost (μ ν : ProbabilityMeasure α) : ℝ≥0∞ :=
  sInf (range fun π : Coupling μ ν ↦ π.pCost p)

/-- The extended-valued `p`-Wasserstein distance, defined as the `p`-th root of
the optimal `p`-th moment. -/
noncomputable def wasserstein (μ ν : ProbabilityMeasure α) : ℝ≥0∞ :=
  (optimalCost p μ ν) ^ ((p : ℝ)⁻¹)

/-- The metric `p`-cost is the general cost specialized to the `p`-th power of `edist`. -/
theorem Coupling.pCost_eq_cost (π : Coupling μ ν) :
    π.pCost p = π.cost (fun z ↦ edist z.1 z.2 ^ p) :=
  rfl

/-- The metric optimal cost is an instance of `optimalCostOf`. -/
theorem optimalCost_eq_optimalCostOf :
    optimalCost p μ ν = optimalCostOf (fun z ↦ edist z.1 z.2 ^ p) μ ν :=
  rfl

theorem optimalCost_le_pCost (π : Coupling μ ν) :
    optimalCost p μ ν ≤ π.pCost p := by
  exact sInf_le ⟨π, rfl⟩

theorem le_optimalCost {a : ℝ≥0∞} (h : ∀ π : Coupling μ ν, a ≤ π.pCost p) :
    a ≤ optimalCost p μ ν := by
  apply le_sInf
  rintro _ ⟨π, rfl⟩
  exact h π

theorem optimalCost_nonneg : 0 ≤ optimalCost p μ ν :=
  bot_le

theorem wasserstein_nonneg : 0 ≤ wasserstein p μ ν :=
  bot_le

theorem wasserstein_le_of_coupling (hp : 0 < p) (π : Coupling μ ν) :
    wasserstein p μ ν ≤ (π.pCost p) ^ ((p : ℝ)⁻¹) := by
  exact ENNReal.rpow_le_rpow (optimalCost_le_pCost p π) (by positivity)

theorem le_wasserstein_of_cost_le {a : ℝ≥0∞} (hp : 0 < p)
    (h : ∀ π : Coupling μ ν, a ^ p ≤ π.pCost p) :
    a ≤ wasserstein p μ ν := by
  have ha : a ^ p ≤ optimalCost p μ ν := le_optimalCost p h
  rw [wasserstein]
  calc
    a = a ^ ((p : ℝ) * (p : ℝ)⁻¹) := by
      rw [mul_inv_cancel₀ (by positivity : (p : ℝ) ≠ 0), ENNReal.rpow_one]
    _ = (a ^ (p : ℝ)) ^ ((p : ℝ)⁻¹) := ENNReal.rpow_mul ..
    _ = (a ^ p) ^ ((p : ℝ)⁻¹) := by rw [ENNReal.rpow_natCast]
    _ ≤ (optimalCost p μ ν) ^ ((p : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow ha (by positivity)

end Cost

section MetricCost

variable {α : Type u} [PseudoMetricSpace α] [MeasurableSpace α]
  (p : ℕ) {μ ν : ProbabilityMeasure α}

/-- In an ordinary pseudo-metric space, `pCost` is exactly the lower integral of
`ENNReal.ofReal (dist x y ^ p)`. -/
theorem Coupling.pCost_eq_lintegral_dist (π : Coupling μ ν) :
    π.pCost p =
      ∫⁻ z, ENNReal.ofReal (dist z.1 z.2 ^ p) ∂(π.joint : Measure (α × α)) := by
  simp only [Coupling.pCost, edist_dist, ENNReal.ofReal_pow dist_nonneg]

end MetricCost

section CompareMoments

variable {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
  [BorelSpace α] [SecondCountableTopology α]
  {μ ν : ProbabilityMeasure α}

/-- On a probability space, the first transport moment of a fixed coupling is bounded by
the square root of its second moment. -/
theorem Coupling.pCost_one_le_pCost_two_rpow (π : Coupling μ ν) :
    π.pCost 1 ≤ (π.pCost 2) ^ ((2 : ℝ)⁻¹) := by
  let d : α × α → ℝ≥0∞ := fun z ↦ edist z.1 z.2
  have hd : AEMeasurable d (π.joint : Measure (α × α)) :=
    measurable_edist.aemeasurable
  have h := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr
    (p := (1 : ℝ)) (q := (2 : ℝ)) (r := (2 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (π.joint : Measure (α × α)) (f := d) (g := fun _ ↦ 1)
    hd aemeasurable_const
  simpa [Coupling.pCost, d] using h

/-- Monotonicity of Wasserstein distance at the two exponents used in the paper. -/
theorem wasserstein_one_le_wasserstein_two :
    wasserstein 1 μ ν ≤ wasserstein 2 μ ν := by
  have hsq : (optimalCost 1 μ ν) ^ 2 ≤ optimalCost 2 μ ν := by
    apply le_optimalCost 2
    intro π
    calc
      (optimalCost 1 μ ν) ^ 2 ≤ (π.pCost 1) ^ 2 :=
        pow_le_pow_left' (optimalCost_le_pCost 1 π) 2
      _ ≤ π.pCost 2 := by
        rw [← ENNReal.rpow_natCast]
        exact (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).mp
          π.pCost_one_le_pCost_two_rpow
  have hroot : optimalCost 1 μ ν ≤ (optimalCost 2 μ ν) ^ ((2 : ℝ)⁻¹) :=
    (ENNReal.le_rpow_inv_iff (by norm_num : (0 : ℝ) < 2)).mpr (by
      simpa using hsq)
  simpa [wasserstein] using hroot

/-- The diagonal coupling has zero positive-order cost. -/
theorem Coupling.pCost_diagonal {p : ℕ} (hp : 0 < p) (μ : ProbabilityMeasure α) :
    (Coupling.diagonal μ).pCost p = 0 := by
  let diag : α → α × α := fun x ↦ (x, x)
  have hdiag : Measurable diag := measurable_id.prodMk measurable_id
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ p ∂Measure.map diag (μ : Measure α)) = 0
  rw [lintegral_map (measurable_edist.pow_const p) hdiag]
  simp [diag, hp.ne']

/-- The optimal positive-order cost of a measure to itself is zero. -/
theorem optimalCost_self {p : ℕ} (hp : 0 < p) (μ : ProbabilityMeasure α) :
    optimalCost p μ μ = 0 := by
  apply le_antisymm
  · calc
      optimalCost p μ μ ≤ (Coupling.diagonal μ).pCost p :=
        optimalCost_le_pCost p (Coupling.diagonal μ)
      _ = 0 := Coupling.pCost_diagonal hp μ
  · exact bot_le

/-- The positive-order Wasserstein distance of a measure to itself is zero. -/
@[simp] theorem wasserstein_self {p : ℕ} (hp : 0 < p) (μ : ProbabilityMeasure α) :
    wasserstein p μ μ = 0 := by
  rw [wasserstein, optimalCost_self hp μ, ENNReal.zero_rpow_of_pos]
  positivity

end CompareMoments

section Pushforward

variable {α : Type u} {β : Type v}
  [PseudoEMetricSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  [PseudoEMetricSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
  {μ ν : ProbabilityMeasure α} (p : ℕ)

omit [PseudoEMetricSpace α] [BorelSpace α] [SecondCountableTopology α] in
/-- The cost of a pushed-forward coupling, written back on the original probability space. -/
theorem Coupling.pCost_map (π : Coupling μ ν) {f : α → β} (hf : Measurable f) :
    (π.map hf hf).pCost p =
      ∫⁻ z, edist (f z.1) (f z.2) ^ p ∂(π.joint : Measure (α × α)) := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ p ∂Measure.map (Prod.map f f)
    (π.joint : Measure (α × α))) = _
  rw [lintegral_map (measurable_edist.pow_const p) (hf.prodMap hf)]
  rfl

/-- Pushing a coupling through a map that scales extended distances by `c` scales its
`p`-th transport moment by `c ^ p`. -/
theorem Coupling.pCost_map_of_edist_eq_mul (π : Coupling μ ν) {f : α → β}
    (hf : Measurable f) (c : ℝ≥0∞)
    (hscale : ∀ x y, edist (f x) (f y) = c * edist x y) :
    (π.map hf hf).pCost p = c ^ p * π.pCost p := by
  rw [π.pCost_map p hf, Coupling.pCost]
  calc
    (∫⁻ z, edist (f z.1) (f z.2) ^ p ∂(π.joint : Measure (α × α))) =
        ∫⁻ z, c ^ p * edist z.1 z.2 ^ p ∂(π.joint : Measure (α × α)) := by
      apply lintegral_congr
      intro z
      rw [hscale, mul_pow]
    _ = c ^ p * ∫⁻ z, edist z.1 z.2 ^ p ∂(π.joint : Measure (α × α)) :=
      lintegral_const_mul'' _ (measurable_edist.pow_const p).aemeasurable

/-- Isometries preserve the cost of every pushed-forward coupling. -/
theorem Coupling.pCost_map_of_edist_eq (π : Coupling μ ν) {f : α → β}
    (hf : Measurable f) (hiso : ∀ x y, edist (f x) (f y) = edist x y) :
    (π.map hf hf).pCost p = π.pCost p := by
  simpa using π.pCost_map_of_edist_eq_mul p hf 1 (by simpa using hiso)

/-- Pushing both marginals through a measurable isometry cannot increase optimal cost. -/
theorem optimalCost_map_le_of_edist_eq {f : α → β} (hf : Measurable f)
    (hiso : ∀ x y, edist (f x) (f y) = edist x y) :
    optimalCost p (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤ optimalCost p μ ν := by
  apply le_optimalCost p
  intro π
  calc
    optimalCost p (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤
        (π.map hf hf).pCost p := optimalCost_le_pCost p (π.map hf hf)
    _ = π.pCost p := π.pCost_map_of_edist_eq p hf hiso

/-- Pushing both marginals through a measurable isometry cannot increase Wasserstein distance. -/
theorem wasserstein_map_le_of_edist_eq {f : α → β} (hf : Measurable f)
    (hiso : ∀ x y, edist (f x) (f y) = edist x y) :
    wasserstein p (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤ wasserstein p μ ν := by
  exact ENNReal.rpow_le_rpow (optimalCost_map_le_of_edist_eq p hf hiso)
    (by positivity)

/-- A measurable isometric equivalence preserves optimal cost exactly. -/
theorem optimalCost_map_measurableEquiv_eq (e : α ≃ᵐ β)
    (hiso : ∀ x y, edist (e x) (e y) = edist x y) :
    optimalCost p (μ.map e.measurable.aemeasurable) (ν.map e.measurable.aemeasurable) =
      optimalCost p μ ν := by
  apply le_antisymm (optimalCost_map_le_of_edist_eq p e.measurable hiso)
  have hiso_symm : ∀ x y, edist (e.symm x) (e.symm y) = edist x y := by
    intro x y
    calc
      edist (e.symm x) (e.symm y) = edist (e (e.symm x)) (e (e.symm y)) :=
        (hiso (e.symm x) (e.symm y)).symm
      _ = edist x y := by simp
  have hrev := optimalCost_map_le_of_edist_eq
    (α := β) (β := α)
    (μ := μ.map e.measurable.aemeasurable) (ν := ν.map e.measurable.aemeasurable)
    p e.symm.measurable hiso_symm
  have hμ :
      (μ.map e.measurable.aemeasurable).map e.symm.measurable.aemeasurable = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map e.symm.measurable e.measurable]
    rw [show (e.symm : β → α) ∘ (e : α → β) = id by
      funext x
      exact e.symm_apply_apply x]
    exact Measure.map_id
  have hν :
      (ν.map e.measurable.aemeasurable).map e.symm.measurable.aemeasurable = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map e.symm.measurable e.measurable]
    rw [show (e.symm : β → α) ∘ (e : α → β) = id by
      funext x
      exact e.symm_apply_apply x]
    exact Measure.map_id
  simpa only [hμ, hν] using hrev

/-- A measurable isometric equivalence preserves Wasserstein distance exactly. -/
theorem wasserstein_map_measurableEquiv_eq (e : α ≃ᵐ β)
    (hiso : ∀ x y, edist (e x) (e y) = edist x y) :
    wasserstein p (μ.map e.measurable.aemeasurable) (ν.map e.measurable.aemeasurable) =
      wasserstein p μ ν := by
  rw [wasserstein, wasserstein, optimalCost_map_measurableEquiv_eq p e hiso]

/-- A measurable map with finite nonnegative scale factor gives the expected scaling upper bound
for optimal transport cost. -/
theorem optimalCost_map_le_of_edist_eq_coe_mul {f : α → β} (hf : Measurable f)
    (c : ℝ≥0) (hscale : ∀ x y, edist (f x) (f y) = (c : ℝ≥0∞) * edist x y) :
    optimalCost p (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤
      (c : ℝ≥0∞) ^ p * optimalCost p μ ν := by
  simp only [optimalCost, sInf_range]
  rw [ENNReal.mul_iInf (a := (c : ℝ≥0∞) ^ p) (by simp)]
  apply le_iInf
  intro π
  refine iInf_le_of_le (π.map hf hf) ?_
  exact le_of_eq (π.pCost_map_of_edist_eq_mul p hf c hscale)

/-- A measurable similarity with scale `c` expands `p`-Wasserstein distance by at most `c`. -/
theorem wasserstein_map_le_of_edist_eq_coe_mul (hp : 0 < p) {f : α → β}
    (hf : Measurable f) (c : ℝ≥0)
    (hscale : ∀ x y, edist (f x) (f y) = (c : ℝ≥0∞) * edist x y) :
    wasserstein p (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤
      (c : ℝ≥0∞) * wasserstein p μ ν := by
  rw [wasserstein, wasserstein]
  calc
    (optimalCost p (μ.map hf.aemeasurable) (ν.map hf.aemeasurable)) ^ ((p : ℝ)⁻¹) ≤
        ((c : ℝ≥0∞) ^ p * optimalCost p μ ν) ^ ((p : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow (optimalCost_map_le_of_edist_eq_coe_mul p hf c hscale)
        (by positivity)
    _ = (c : ℝ≥0∞) * (optimalCost p μ ν) ^ ((p : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity : (p : ℝ) ≠ 0),
        ENNReal.rpow_one]

end Pushforward

end RotationMixing

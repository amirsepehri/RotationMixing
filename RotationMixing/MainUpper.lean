import RotationMixing.KernelContraction
import RotationMixing.Sampler
import RotationMixing.Triangular
import RotationMixing.Frame
import RotationMixing.PermutationIsotropy
import RotationMixing.HaarMoments
import RotationMixing.Quantitative
import RotationMixing.PaperMetrics

/-!
# The finite upper bound for the Kac sweep sampler

This module connects the abstract measure-level iteration in
`KernelContraction` to the concrete sampler.  It proves that a fair mixture of
the two fixed permutation-parity sweep laws is exactly the manuscript's sweep
law, then derives every displayed finite and exponential upper bound.

The sole unproved analytic input is packaged as
`SamplerLocalToGlobalCertificate`.  Its contraction is restricted to the
single admissible orbit of matched determinant-component pairs generated from
the initial coupling.  In particular, this file never assumes the false
statement that a fixed-parity sweep contracts pairs lying in different
components of the orthogonal group.
-/

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace RotationMixing

noncomputable section


universe u v

/-- Apply a random left factor to a law. -/
def randomLeftLaw {G : Type u} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
    (κ μ : ProbabilityMeasure G) : ProbabilityMeasure G :=
  (κ.prod μ).map measurable_mul.aemeasurable

/-- Couple two random-left-multiplication outputs by sharing the left factor. -/
def sharedRandomLeftCoupling {G : Type u} [MeasurableSpace G] [Group G]
    [MeasurableMul₂ G] (κ : ProbabilityMeasure G) {μ ν : ProbabilityMeasure G}
    (π : Coupling μ ν) : Coupling (randomLeftLaw κ μ) (randomLeftLaw κ ν) where
  joint := (κ.prod π.joint).map
    ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.mul (measurable_snd.comp measurable_snd))).aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    rw [Measure.map_map measurable_fst
      ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd)))]
    unfold randomLeftLaw
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map (fun z : G × (G × G) ↦ z.1 * z.2.1)
      ((κ : Measure G).prod (π.joint : Measure (G × G))) =
        Measure.map (fun z : G × G ↦ z.1 * z.2)
          ((κ : Measure G).prod (μ : Measure G))
    rw [← π.map_fst_toMeasure]
    have hprod := Measure.map_prod_map (κ : Measure G)
      (π.joint : Measure (G × G)) measurable_id measurable_fst
    simp only [Measure.map_id] at hprod
    rw [hprod, Measure.map_map measurable_mul (measurable_id.prodMap measurable_fst)]
    rfl

  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    rw [Measure.map_map measurable_snd
      ((measurable_fst.mul (measurable_fst.comp measurable_snd)).prodMk
        (measurable_fst.mul (measurable_snd.comp measurable_snd)))]
    unfold randomLeftLaw
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map (fun z : G × (G × G) ↦ z.1 * z.2.2)
      ((κ : Measure G).prod (π.joint : Measure (G × G))) =
        Measure.map (fun z : G × G ↦ z.1 * z.2)
          ((κ : Measure G).prod (ν : Measure G))
    rw [← π.map_snd_toMeasure]
    have hprod := Measure.map_prod_map (κ : Measure G)
      (π.joint : Measure (G × G)) measurable_id measurable_snd
    simp only [Measure.map_id] at hprod
    rw [hprod, Measure.map_map measurable_mul (measurable_id.prodMap measurable_snd)]
    rfl

/-- A measurable map that is `c`-Lipschitz multiplies the squared cost of a
specified pushed-forward coupling by at most `c²`. -/
theorem Coupling.pCost_map_le_of_edist_le_mul
    {α : Type u} {β : Type v}
    [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    [PseudoEMetricSpace β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β]
    {μ ν : ProbabilityMeasure α} (π : Coupling μ ν) {f : α → β}
    (hf : Measurable f) (c : ℝ≥0)
    (hscale : ∀ x y, edist (f x) (f y) ≤ (c : ℝ≥0∞) * edist x y) :
    (π.map hf hf).pCost 2 ≤ (c : ℝ≥0∞) ^ 2 * π.pCost 2 := by
  rw [π.pCost_map 2 hf, Coupling.pCost]
  calc
    (∫⁻ z, edist (f z.1) (f z.2) ^ 2 ∂(π.joint : Measure (α × α))) ≤
        ∫⁻ z, ((c : ℝ≥0∞) * edist z.1 z.2) ^ 2 ∂(π.joint : Measure (α × α)) := by
      apply lintegral_mono
      intro z
      exact pow_le_pow_left₀ bot_le (hscale z.1 z.2) 2
    _ = ∫⁻ z, (c : ℝ≥0∞) ^ 2 * edist z.1 z.2 ^ 2 ∂(π.joint : Measure (α × α)) := by
      congr 1
      funext z
      rw [mul_pow]
    _ = (c : ℝ≥0∞) ^ 2 * ∫⁻ z, edist z.1 z.2 ^ 2 ∂(π.joint : Measure (α × α)) :=
      lintegral_const_mul'' _ (measurable_edist.pow_const 2).aemeasurable

/-- A measurable `c`-Lipschitz map multiplies quadratic Wasserstein distance
by at most `c`. -/
theorem wasserstein_map_le_of_edist_le_mul
    {α : Type u} {β : Type v}
    [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    [PseudoEMetricSpace β] [MeasurableSpace β]
    [BorelSpace β] [SecondCountableTopology β]
    {μ ν : ProbabilityMeasure α} {f : α → β}
    (hf : Measurable f) (c : ℝ≥0)
    (hscale : ∀ x y, edist (f x) (f y) ≤ (c : ℝ≥0∞) * edist x y) :
    wasserstein 2 (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤
      (c : ℝ≥0∞) * wasserstein 2 μ ν := by
  rw [wasserstein, wasserstein]
  have hcost : optimalCost 2 (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤
      (c : ℝ≥0∞) ^ 2 * optimalCost 2 μ ν := by
    simp only [optimalCost, sInf_range]
    rw [ENNReal.mul_iInf (a := (c : ℝ≥0∞) ^ 2) (by simp)]
    apply le_iInf
    intro π
    refine iInf_le_of_le (π.map hf hf) ?_
    exact π.pCost_map_le_of_edist_le_mul hf c hscale
  calc
    (optimalCost 2 (μ.map hf.aemeasurable) (ν.map hf.aemeasurable)) ^ ((2 : ℝ)⁻¹) ≤
        ((c : ℝ≥0∞) ^ 2 * optimalCost 2 μ ν) ^ ((2 : ℝ)⁻¹) :=
      ENNReal.rpow_le_rpow hcost (by positivity)
    _ = (c : ℝ≥0∞) * (optimalCost 2 μ ν) ^ ((2 : ℝ)⁻¹) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num

/-- `sqrt 2`, packaged as a nonnegative real Lipschitz constant. -/
noncomputable def sqrtTwoNNReal : ℝ≥0 :=
  ⟨Real.sqrt 2, Real.sqrt_nonneg _⟩

@[simp] theorem coe_sqrtTwoNNReal : (sqrtTwoNNReal : ℝ) = Real.sqrt 2 := rfl

/-- Push an intrinsic coupling into the Frobenius model using the manuscript's
chord-versus-intrinsic comparison, then normalize by `sqrt n`. -/
theorem normalizedWasserstein_map_le_of_chord_le
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (n : ℕ) (hn : 0 < n) (μ ν : ProbabilityMeasure α)
    (f : α → OrthogonalMatrix n) (hf : Measurable f)
    (hchord : ∀ x y, edist (f x) (f y) ≤
      (sqrtTwoNNReal : ℝ≥0∞) * edist x y) :
    normalizedWasserstein 2 n (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) ≤
      ENNReal.ofReal (normalizedComparisonFactor n) * wasserstein 2 μ ν := by
  unfold normalizedWasserstein frobeniusWasserstein
  calc
    wasserstein 2 (μ.map hf.aemeasurable) (ν.map hf.aemeasurable) /
        ENNReal.ofReal (Real.sqrt n) ≤
      ((sqrtTwoNNReal : ℝ≥0∞) * wasserstein 2 μ ν) /
        ENNReal.ofReal (Real.sqrt n) :=
      ENNReal.div_le_div_right
        (@wasserstein_map_le_of_edist_le_mul α (OrthogonalMatrix n)
          _ _ _ _ (orthogonalGroupMetricSpace n).toPseudoEMetricSpace
          (orthogonalGroupMeasurableSpace n) (orthogonalGroupBorelSpace n)
          (orthogonalGroupSecondCountableTopology n) μ ν f hf sqrtTwoNNReal hchord) _
    _ = ENNReal.ofReal (normalizedComparisonFactor n) * wasserstein 2 μ ν := by
      have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
      have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
      rw [ENNReal.coe_nnreal_eq]
      rw [coe_sqrtTwoNNReal]
      calc
        ENNReal.ofReal (Real.sqrt 2) * wasserstein 2 μ ν /
            ENNReal.ofReal (Real.sqrt n) =
          (ENNReal.ofReal (Real.sqrt 2) / ENNReal.ofReal (Real.sqrt n)) *
            wasserstein 2 μ ν := by
              simp only [div_eq_mul_inv]
              ac_rfl
        _ = ENNReal.ofReal (Real.sqrt 2 / Real.sqrt n) * wasserstein 2 μ ν := by
          rw [ENNReal.ofReal_div_of_pos hsqrtn]
        _ = ENNReal.ofReal (normalizedComparisonFactor n) * wasserstein 2 μ ν := by
          congr 2
          rw [normalizedComparisonFactor, ← Real.sqrt_div (by positivity)]

/-- Uniform probability on a nonempty finite discrete type. -/
def finiteUniformProbability (α : Type*) [MeasurableSpace α] [Fintype α]
    [Nonempty α] : ProbabilityMeasure α :=
  ⟨ProbabilityTheory.uniformOn Set.univ, by infer_instance⟩

theorem finiteUniformProbability_map_equiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (finiteUniformProbability α).map (Measurable.of_discrete : Measurable e).aemeasurable =
      finiteUniformProbability β := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro b
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  simp only [finiteUniformProbability, ProbabilityMeasure.coe_mk,
    ProbabilityTheory.uniformOn_univ]
  rw [Fintype.card_congr e]
  have hpre : e ⁻¹' ({b} : Set β) = {e.symm b} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      apply e.injective
      simpa using h
    · rintro rfl
      simp
  rw [hpre]
  rw [Measure.count_singleton, Measure.count_singleton]

@[simp]
theorem finiteUniformProbability_singleton
    (α : Type*) [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] [Nonempty α] (a : α) :
    ((finiteUniformProbability α : ProbabilityMeasure α) : Measure α) {a} =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [finiteUniformProbability, ProbabilityMeasure.coe_mk,
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  simp [div_eq_mul_inv]

abbrev EvenPermutation (N : ℕ) := alternatingGroup (Fin N)

instance (N : ℕ) : Nonempty (EvenPermutation N) :=
  ⟨⟨1, by simp⟩⟩

def firstIndex (d : ℕ) : Fin (d + 1) := ⟨0, by omega⟩

def secondIndex (d : ℕ) (hd : 1 ≤ d) : Fin (d + 1) := ⟨1, by omega⟩

theorem firstIndex_ne_secondIndex (d : ℕ) (hd : 1 ≤ d) :
    firstIndex d ≠ secondIndex d hd := by
  apply Fin.ne_of_val_ne
  simp [firstIndex, secondIndex]

def parityPermutationMap (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    EvenPermutation (d + 1) → Equiv.Perm (Fin (d + 1)) :=
  parityPermutation odd (firstIndex d) (secondIndex d hd)

theorem parityPermutationMap_sign (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (σ : EvenPermutation (d + 1)) :
    Equiv.Perm.sign (parityPermutationMap d hd odd σ) = if odd then -1 else 1 := by
  exact parityPermutation_sign odd (firstIndex_ne_secondIndex d hd) σ

theorem measurable_parityPermutationMap (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    Measurable (parityPermutationMap d hd odd) :=
  Measurable.of_discrete

def parityPermutationLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (Equiv.Perm (Fin (d + 1))) :=
  (finiteUniformProbability (EvenPermutation (d + 1))).map
    (measurable_parityPermutationMap d hd odd).aemeasurable

def permutationParityEquiv (d : ℕ) (hd : 1 ≤ d) :
    EvenPermutation (d + 1) × Bool ≃ Equiv.Perm (Fin (d + 1)) :=
  parityDecomposition (firstIndex_ne_secondIndex d hd)

@[simp]
theorem permutationParityEquiv_apply (d : ℕ) (hd : 1 ≤ d)
    (z : EvenPermutation (d + 1) × Bool) :
    permutationParityEquiv d hd z = parityPermutationMap d hd z.2 z.1 := rfl

theorem parityPermutationLaw_singleton (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (pi : Equiv.Perm (Fin (d + 1))) :
    ((parityPermutationLaw d hd odd :
      ProbabilityMeasure (Equiv.Perm (Fin (d + 1)))) :
        Measure (Equiv.Perm (Fin (d + 1)))) {pi} =
      if odd = ((permutationParityEquiv d hd).symm pi).2 then
        (Fintype.card (EvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ else 0 := by
  rw [parityPermutationLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_parityPermutationMap d hd odd)
      (measurableSet_singleton pi)]
  let e := permutationParityEquiv d hd
  let z := e.symm pi
  have hiff (sigma : EvenPermutation (d + 1)) :
      parityPermutationMap d hd odd sigma = pi ↔ (sigma, odd) = z := by
    change e (sigma, odd) = pi ↔ _
    rw [← e.apply_symm_apply pi]
    exact e.injective.eq_iff
  by_cases hodd : odd = z.2
  · have hpre : parityPermutationMap d hd odd ⁻¹' ({pi} :
        Set (Equiv.Perm (Fin (d + 1))) ) = {z.1} := by
      ext sigma
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
      constructor
      · intro h
        exact congrArg Prod.fst h
      · intro h
        apply Prod.ext h
        exact hodd
    rw [hpre, finiteUniformProbability_singleton]
    simp [e, z, hodd]
  · have hpre : parityPermutationMap d hd odd ⁻¹' ({pi} :
        Set (Equiv.Perm (Fin (d + 1))) ) = ∅ := by
      ext sigma
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff,
        Set.mem_empty_iff_false]
      constructor
      · intro h
        exact (hodd (congrArg Prod.snd h)).elim
      · intro h
        exact h.elim
    rw [hpre]
    simp [e, z, hodd]

theorem parityPermutationLaw_fair_mixture (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (parityPermutationLaw d hd) =
      uniformPermutation (d + 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro pi
  simp only [probabilityMixture_toMeasure, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  simp_rw [parityPermutationLaw_singleton d hd]
  let e := permutationParityEquiv d hd
  let odd₀ := (e.symm pi).2
  have hsum :
      (∑ odd : Bool, (ParityCouplingKernel.fairWeight odd : ℝ≥0∞) *
        (if odd = odd₀ then
          (Fintype.card (EvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ else 0)) =
        (2 : ℝ≥0∞)⁻¹ *
          (Fintype.card (EvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ := by
    cases odd₀ <;> norm_num [ParityCouplingKernel.fairWeight, Fintype.univ_bool]
  rw [show ((permutationParityEquiv d hd).symm pi).2 = odd₀ by rfl, hsum]
  change (2 : ℝ≥0∞)⁻¹ *
      (Fintype.card (EvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ =
    ProbabilityTheory.uniformOn Set.univ {pi}
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool] at hcard
  rw [← hcard]
  norm_num [Nat.cast_mul, div_eq_mul_inv]
  rw [ENNReal.mul_inv (by simp) (by simp)]
  ac_rfl

/-- Angles together with a permutation of prescribed parity. -/
def paritySweepParameterLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (SweepRandomness d) :=
  (ProbabilityMeasure.pi fun _ : Fin d ↦ uniformAngle).prod
    (parityPermutationLaw d hd odd)

theorem paritySweepParameterLaw_fair_mixture (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (paritySweepParameterLaw d hd) =
      sweepParameterLaw d := by
  unfold sweepParameterLaw
  rw [← parityPermutationLaw_fair_mixture d hd]
  apply ProbabilityMeasure.toMeasure_injective
  simp [probabilityMixture_toMeasure, paritySweepParameterLaw,
    Fintype.univ_bool, Measure.prod_add, Measure.prod_smul_right]

/-- The factor law of a sweep conditioned on permutation parity. -/
def paritySweepFactorLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (paritySweepParameterLaw d hd odd).map
    (measurable_sweepFactor d).aemeasurable

theorem paritySweepFactorLaw_fair_mixture (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (paritySweepFactorLaw d hd) =
      sweepLaw d := by
  unfold paritySweepFactorLaw sweepLaw
  rw [← probabilityMixture_map ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum (paritySweepParameterLaw d hd)
    (measurable_sweepFactor d)]
  rw [paritySweepParameterLaw_fair_mixture]

theorem randomLeftLaw_fair_mixture
    {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
    (κ : Bool → ProbabilityMeasure G) (μ : ProbabilityMeasure G) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (fun odd ↦ randomLeftLaw (κ odd) μ) =
      randomLeftLaw
        (probabilityMixture ParityCouplingKernel.fairWeight
          ParityCouplingKernel.fairWeight_sum κ) μ := by
  unfold randomLeftLaw
  rw [← probabilityMixture_map ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum (fun odd ↦ (κ odd).prod μ) measurable_mul]
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probabilityMixture_toMeasure, ProbabilityMeasure.toMeasure_prod,
    Fintype.univ_bool]
  simp only [Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_singleton]
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]

theorem concreteFullSweepLaw (d : ℕ) (hd : 1 ≤ d)
    (μ : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (fun odd ↦ randomLeftLaw (paritySweepFactorLaw d hd odd) μ) =
      randomLeftLaw (sweepLaw d) μ := by
  rw [randomLeftLaw_fair_mixture, paritySweepFactorLaw_fair_mixture]

/-- The concrete parity-conditioned laws.  Its default lift is the synchronous
one; contraction is deliberately *not* claimed for that lift. -/
noncomputable def concreteParityKernel (d : ℕ) (hd : 1 ≤ d) :
    ParityCouplingKernel (OrthogonalMatrix (d + 1)) where
  law odd := randomLeftLaw (paritySweepFactorLaw d hd odd)
  lift odd {_ _} pi := sharedRandomLeftCoupling (paritySweepFactorLaw d hd odd) pi

/-- A component-restricted one-step certificate.  `admissible` is the set of
matched pairs whose two conditionals really live in the correspondingly
labelled determinant component.  Requiring contraction only there avoids the
false cross-component assertion made by an unrestricted `Contracts`. -/
structure RestrictedOrbitContraction
    {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (K : ℕ → ParityCouplingKernel α) (F : ℕ → DeterministicIsometry α)
    (initial : MatchedComponentPair α) (r : ℝ≥0) where
  admissible : MatchedComponentPair α → Prop
  initial_admissible : admissible initial
  step_admissible : ∀ t L, admissible L → admissible (sweepPairThenFactor (K t) (F t) L)
  step_contraction : ∀ t L, admissible L →
    (sweepPairThenFactor (K t) (F t) L).wasserstein ≤
      (r : ℝ≥0∞) * L.wasserstein

namespace RestrictedOrbitContraction

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [BorelSpace α] [SecondCountableTopology α]
  {K : ℕ → ParityCouplingKernel α} {F : ℕ → DeterministicIsometry α}
  {initial : MatchedComponentPair α} {r : ℝ≥0}

theorem admissible_iterate (C : RestrictedOrbitContraction K F initial r) (m : ℕ) :
    C.admissible (iterateSweepPairs K F m initial) := by
  induction m with
  | zero => simpa [iterateSweepPairs] using C.initial_admissible
  | succ m ih =>
      exact C.step_admissible m _ ih

theorem iterate_le (C : RestrictedOrbitContraction K F initial r) (m : ℕ) :
    (iterateSweepPairs K F m initial).wasserstein ≤
      (r : ℝ≥0∞) ^ m * initial.wasserstein := by
  induction m with
  | zero => simp [iterateSweepPairs]
  | succ m ih =>
      calc
        (iterateSweepPairs K F (m + 1) initial).wasserstein =
            (sweepPairThenFactor (K m) (F m)
              (iterateSweepPairs K F m initial)).wasserstein := rfl
        _ ≤ (r : ℝ≥0∞) * (iterateSweepPairs K F m initial).wasserstein :=
          C.step_contraction m _ (C.admissible_iterate m)
        _ ≤ (r : ℝ≥0∞) * ((r : ℝ≥0∞) ^ m * initial.wasserstein) :=
          mul_le_mul_of_nonneg_left ih bot_le
        _ = (r : ℝ≥0∞) ^ (m + 1) * initial.wasserstein := by
          rw [pow_succ]
          ac_rfl

end RestrictedOrbitContraction

/-- The exact intrinsic local-to-global bridge for the concrete sampler.

The auxiliary type `α` carries the intrinsic metric `D`; this is intentionally
not the installed Frobenius metric on `OrthogonalMatrix`.  The realization map
formally identifies each fixed-parity abstract kernel with the concrete
fixed-parity sweep law, records that admissible conditional laws have a common
determinant, and satisfies the chord bound `d_F ≤ sqrt 2 D`.  The endpoint
equalities connect the iterated intrinsic laws to `processLaw` and Haar.

Thus the only contraction requested is along the admissible same-component
orbit.  No estimate is asserted for cross-component pairs. -/
structure SamplerLocalToGlobalCertificate
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) where
  /-- The fixed-parity sweep kernel on the intrinsic model. -/
  kernel : ParityCouplingKernel α
  /-- Deterministic inter-sweep isometries on the intrinsic model. -/
  factors : ℕ → DeterministicIsometry α
  /-- Initial determinant-matched pair. -/
  initial : MatchedComponentPair α
  /-- The genuinely analytic input: exact rate contraction only along the
  admissible orbit generated from `initial`. -/
  restricted : RestrictedOrbitContraction (fun _ ↦ kernel) factors initial
    (contractionRateNNReal (d + 1))
  /-- Component intrinsic diameter at time zero. -/
  initial_diameter : initial.wasserstein ≤
    ENNReal.ofReal (intrinsicDiameterBound (d + 1))
  /-- Forget the intrinsic metric and realize a state as an orthogonal matrix. -/
  realization : α → OrthogonalMatrix (d + 1)
  measurable_realization : Measurable realization
  /-- Each parity-conditioned intrinsic kernel pushes forward to the concrete
  parity-conditioned sweep kernel. -/
  realizes_fixed_parity : ∀ odd μ,
    ((kernel.law odd μ).map measurable_realization.aemeasurable) =
      randomLeftLaw (paritySweepFactorLaw d hd odd)
        (μ.map measurable_realization.aemeasurable)
  /-- Admissibility formally means that corresponding conditional laws lie in
  one and the same determinant component. -/
  admissible_has_fixed_determinant : ∀ L, restricted.admissible L → ∀ sigma,
    (∀ᵐ y ∂(L.left sigma : Measure α),
      Matrix.det (realization y : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        if sigma then -1 else 1) ∧
    (∀ᵐ y ∂(L.right sigma : Measure α),
      Matrix.det (realization y : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
        if sigma then -1 else 1)
  /-- The left endpoint is exactly the sampler law from `Sampler`. -/
  final_left :
    ((iterateSweepPairs (fun _ ↦ kernel) factors m initial).leftMixture.map
      measurable_realization.aemeasurable) = processLaw d m A x
  /-- The comparison endpoint is normalized Haar measure on the full group. -/
  final_right :
    ((iterateSweepPairs (fun _ ↦ kernel) factors m initial).rightMixture.map
      measurable_realization.aemeasurable) =
        haarProbability (OrthogonalMatrix (d + 1))
  /-- The Frobenius chord is at most `sqrt 2` times intrinsic distance. -/
  chord_le_intrinsic : ∀ y z,
    edist (realization y) (realization z) ≤
      (sqrtTwoNNReal : ℝ≥0∞) * edist y z

/-- Iterate the component-restricted intrinsic contraction and insert the
initial intrinsic diameter bound. -/
theorem sampler_component_iterate_le
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m hd A x) :
    (iterateSweepPairs (fun _ ↦ C.kernel) C.factors m C.initial).wasserstein ≤
      (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
        ENNReal.ofReal (intrinsicDiameterBound (d + 1)) := by
  exact (C.restricted.iterate_le m).trans
    (mul_le_mul_of_nonneg_left C.initial_diameter bot_le)

/-- Convert the final intrinsic matched-component bound to the normalized
Frobenius Wasserstein distance of the concrete sampler. -/
theorem sampler_metric_comparison
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m hd A x) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (iterateSweepPairs (fun _ ↦ C.kernel) C.factors m C.initial).wasserstein := by
  let L := iterateSweepPairs (fun _ ↦ C.kernel) C.factors m C.initial
  rw [← C.final_left, ← C.final_right]
  exact (normalizedWasserstein_map_le_of_chord_le (d + 1) (by omega)
    L.leftMixture L.rightMixture C.realization C.measurable_realization
    C.chord_le_intrinsic).trans
      (mul_le_mul_of_nonneg_left L.ordinary_wasserstein_le bot_le)

/-- The concrete normalized `b_n r_n^m` estimate. -/
theorem sampler_normalized_rate_bound
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m hd A x) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  calc
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (iterateSweepPairs (fun _ ↦ C.kernel) C.factors m C.initial).wasserstein :=
      sampler_metric_comparison d m hd A x C
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (sampler_component_iterate_le d m hd A x C) bot_le
    _ = ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
      rw [ENNReal.coe_nnreal_eq]
      rw [coe_contractionRateNNReal]
      rw [← ENNReal.ofReal_pow (contractionRate_nonneg (d + 1)) m]
      rw [show ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
          (ENNReal.ofReal (contractionRate (d + 1) ^ m) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) =
          (ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) *
              ENNReal.ofReal (contractionRate (d + 1) ^ m) by ac_rfl]
      rw [← ENNReal.ofReal_mul (normalizedComparisonFactor_nonneg (d + 1))]
      rw [comparison_mul_intrinsicDiameterBound]
      rw [ENNReal.ofReal_mul (diameterConstant_nonneg (d + 1))]

/-- The exponential relaxation `π exp (-m/n)` of the normalized rate bound. -/
theorem sampler_normalized_exponential_bound
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 2 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m (by omega) A x) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  exact (sampler_normalized_rate_bound d m (by omega) A x C).trans
    (ENNReal.ofReal_le_ofReal
      (diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)))

/-- The independent Haar coupling gives the dimension-free `sqrt 2` cap in
the normalized metric. -/
theorem normalizedWasserstein_two_orthogonalHaar_le_sqrtTwo
    (n : ℕ) (hn : 0 < n) (μ : ProbabilityMeasure (OrthogonalMatrix n)) :
    normalizedWasserstein 2 n μ (haarProbability (OrthogonalMatrix n)) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  refine (normalizedWasserstein_two_orthogonalHaar_le_independent_raw μ).trans_eq ?_
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrtn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnreal
  have hrpow : (2 * (n : ℝ)) ^ ((2 : ℝ)⁻¹) =
      Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  calc
    (ENNReal.ofReal (2 * (n : ℝ))) ^ ((2 : ℝ)⁻¹) /
        ENNReal.ofReal (Real.sqrt n) =
      ENNReal.ofReal ((2 * (n : ℝ)) ^ ((2 : ℝ)⁻¹)) /
        ENNReal.ofReal (Real.sqrt n) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ = ENNReal.ofReal (Real.sqrt (2 * (n : ℝ))) /
        ENNReal.ofReal (Real.sqrt n) := by
          rw [hrpow]
    _ = ENNReal.ofReal
        (Real.sqrt (2 * (n : ℝ)) / Real.sqrt n) := by
          rw [ENNReal.ofReal_div_of_pos hsqrtn]
    _ = ENNReal.ofReal (Real.sqrt 2) := by
      congr 1
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp

/-- Combine the sharp-rate estimate with the independent-coupling `sqrt 2`
cap. -/
theorem sampler_normalized_upper_min
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 2 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m (by omega) A x) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_orthogonalHaar_le_sqrtTwo
      (d + 1) (by omega) (processLaw d m A x)
  · exact sampler_normalized_rate_bound d m (by omega) A x C

/-- Replacing `b_n r_n^m` by its exponential majorant preserves the minimum. -/
theorem sampler_normalized_upper_min_exp
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 2 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m (by omega) A x) :
    normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_orthogonalHaar_le_sqrtTwo
      (d + 1) (by omega) (processLaw d m A x)
  · exact sampler_normalized_exponential_bound d m hd A x C

/-- The unnormalized Frobenius form of the sharp-rate estimate. -/
theorem sampler_frobenius_rate_bound
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m hd A x) :
    frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1) (processLaw d m A x)
          (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (sampler_normalized_rate_bound d m hd A x C) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc, sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

/-- The unnormalized exponential estimate. -/
theorem sampler_frobenius_exponential_bound
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 2 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m (by omega) A x) :
    frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1) (processLaw d m A x)
          (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (sampler_normalized_exponential_bound d m hd A x C) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- The manuscript's finite upper theorem, with matrix order `d + 1`.
All four conclusions after the intrinsic certificate are proved. -/
theorem manuscript_wasserstein_upper
    {α : Type u} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (d m : ℕ) (hd : 2 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (C : SamplerLocalToGlobalCertificate (α := α) d m (by omega) A x) :
    (normalizedWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m))) ∧
    (min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))))) ∧
    (frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨sampler_normalized_upper_min d m hd A x C, ?_,
    sampler_frobenius_rate_bound d m (by omega) A x C,
    sampler_frobenius_exponential_bound d m hd A x C⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

end
end RotationMixing

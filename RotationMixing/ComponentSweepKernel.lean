import RotationMixing.IntrinsicComponent
import RotationMixing.ComponentHaar
import RotationMixing.CompactKernelContraction
import RotationMixing.Sampler
import RotationMixing.PermutationIsotropy
import RotationMixing.Triangular

/-!
# Fixed-parity sweep kernels on determinant components

The sampler factor `Q(theta) P(sigma)` has determinant equal to the parity of
`sigma`.  Thus a fixed-parity sweep is naturally a heterogeneous Markov
kernel: it sends the determinant-`s` component to the determinant-`sign * s`
component.  Keeping the source and target component types explicit prevents
any accidental assertion that an odd sweep preserves a component.
-/

open MeasureTheory Set Matrix
open ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory

namespace RotationMixing

noncomputable section

/-- The finite parameter space for the even part of a fixed-parity
permutation. -/
abbrev ComponentEvenPermutation (N : ℕ) := alternatingGroup (Fin N)

instance (N : ℕ) : Nonempty (ComponentEvenPermutation N) :=
  ⟨⟨1, by simp⟩⟩

/-- Uniform probability on a nonempty finite measurable type. -/
def componentFiniteUniformProbability (α : Type*) [MeasurableSpace α]
    [Fintype α] [Nonempty α] : ProbabilityMeasure α :=
  ⟨ProbabilityTheory.uniformOn Set.univ, by infer_instance⟩

theorem componentFiniteUniformProbability_map_equiv
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (e : α ≃ β) :
    (componentFiniteUniformProbability α).map
        (Measurable.of_discrete : Measurable e).aemeasurable =
      componentFiniteUniformProbability β := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro b
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton b)]
  simp only [componentFiniteUniformProbability, ProbabilityMeasure.coe_mk,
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
  rw [hpre, Measure.count_singleton, Measure.count_singleton]

@[simp]
theorem componentFiniteUniformProbability_singleton
    (α : Type*) [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] [Nonempty α] (a : α) :
    ((componentFiniteUniformProbability α : ProbabilityMeasure α) : Measure α) {a} =
      (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [componentFiniteUniformProbability, ProbabilityMeasure.coe_mk,
    ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  simp [div_eq_mul_inv]

/-- The two fixed coordinates used to represent the odd coset. -/
def componentFirstIndex (d : ℕ) : Fin (d + 1) := ⟨0, by omega⟩

def componentSecondIndex (d : ℕ) (hd : 1 ≤ d) : Fin (d + 1) :=
  ⟨1, by omega⟩

theorem componentFirstIndex_ne_secondIndex (d : ℕ) (hd : 1 ≤ d) :
    componentFirstIndex d ≠ componentSecondIndex d hd := by
  apply Fin.ne_of_val_ne
  simp [componentFirstIndex, componentSecondIndex]

/-- A uniform even permutation, optionally followed by the fixed
transposition. -/
def componentParityPermutation (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ComponentEvenPermutation (d + 1) → Equiv.Perm (Fin (d + 1)) :=
  parityPermutation odd (componentFirstIndex d) (componentSecondIndex d hd)

@[simp]
theorem componentParityPermutation_sign (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (sigma : ComponentEvenPermutation (d + 1)) :
    Equiv.Perm.sign (componentParityPermutation d hd odd sigma) =
      if odd then -1 else 1 := by
  exact parityPermutation_sign odd
    (componentFirstIndex_ne_secondIndex d hd) sigma

theorem measurable_componentParityPermutation (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Measurable (componentParityPermutation d hd odd) :=
  Measurable.of_discrete

theorem continuous_componentParityPermutation (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Continuous (componentParityPermutation d hd odd) :=
  continuous_of_discreteTopology

/-- The parity decomposition, with the same representatives as
`componentParityPermutation`. -/
def componentPermutationParityEquiv (d : ℕ) (hd : 1 ≤ d) :
    ComponentEvenPermutation (d + 1) × Bool ≃ Equiv.Perm (Fin (d + 1)) :=
  parityDecomposition (componentFirstIndex_ne_secondIndex d hd)

@[simp]
theorem componentPermutationParityEquiv_apply (d : ℕ) (hd : 1 ≤ d)
    (z : ComponentEvenPermutation (d + 1) × Bool) :
    componentPermutationParityEquiv d hd z =
      componentParityPermutation d hd z.2 z.1 := rfl

/-- Uniform law on one prescribed permutation-parity class. -/
def componentParityPermutationLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (Equiv.Perm (Fin (d + 1))) :=
  (componentFiniteUniformProbability (ComponentEvenPermutation (d + 1))).map
    (measurable_componentParityPermutation d hd odd).aemeasurable

theorem componentParityPermutationLaw_singleton (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (pi : Equiv.Perm (Fin (d + 1))) :
    ((componentParityPermutationLaw d hd odd :
      ProbabilityMeasure (Equiv.Perm (Fin (d + 1)))) :
        Measure (Equiv.Perm (Fin (d + 1)))) {pi} =
      if odd = ((componentPermutationParityEquiv d hd).symm pi).2 then
        (Fintype.card (ComponentEvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ else 0 := by
  rw [componentParityPermutationLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_componentParityPermutation d hd odd)
      (measurableSet_singleton pi)]
  let e := componentPermutationParityEquiv d hd
  let z := e.symm pi
  have hiff (sigma : ComponentEvenPermutation (d + 1)) :
      componentParityPermutation d hd odd sigma = pi ↔ (sigma, odd) = z := by
    change e (sigma, odd) = pi ↔ _
    rw [← e.apply_symm_apply pi]
    exact e.injective.eq_iff
  by_cases hodd : odd = z.2
  · have hpre : componentParityPermutation d hd odd ⁻¹' ({pi} :
        Set (Equiv.Perm (Fin (d + 1)))) = {z.1} := by
      ext sigma
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hiff]
      constructor
      · intro h
        exact congrArg Prod.fst h
      · intro h
        apply Prod.ext h
        exact hodd
    rw [hpre, componentFiniteUniformProbability_singleton]
    simp [e, z, hodd]
  · have hpre : componentParityPermutation d hd odd ⁻¹' ({pi} :
        Set (Equiv.Perm (Fin (d + 1)))) = ∅ := by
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

/-- A fair mixture of the two parity-class laws is uniform on all
permutations. -/
theorem componentParityPermutationLaw_fair_mixture (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (componentParityPermutationLaw d hd) =
      uniformPermutation (d + 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_singleton
  intro pi
  simp only [probabilityMixture_toMeasure, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  simp_rw [componentParityPermutationLaw_singleton d hd]
  let e := componentPermutationParityEquiv d hd
  let odd0 := (e.symm pi).2
  have hsum :
      (∑ odd : Bool, (ParityCouplingKernel.fairWeight odd : ℝ≥0∞) *
        (if odd = odd0 then
          (Fintype.card (ComponentEvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ else 0)) =
        (2 : ℝ≥0∞)⁻¹ *
          (Fintype.card (ComponentEvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ := by
    cases odd0 <;>
      norm_num [ParityCouplingKernel.fairWeight, Fintype.univ_bool]
  rw [show ((componentPermutationParityEquiv d hd).symm pi).2 = odd0 by rfl,
    hsum]
  change (2 : ℝ≥0∞)⁻¹ *
      (Fintype.card (ComponentEvenPermutation (d + 1)) : ℝ≥0∞)⁻¹ =
    ProbabilityTheory.uniformOn Set.univ {pi}
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton]
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_prod, Fintype.card_bool] at hcard
  rw [← hcard]
  norm_num [Nat.cast_mul, div_eq_mul_inv]
  rw [ENNReal.mul_inv (by simp) (by simp)]
  ac_rfl

/-- Angles and the even coordinate of a fixed-parity permutation. -/
abbrev ComponentSweepRandomness (d : ℕ) :=
  (Fin d → Real.Angle) × ComponentEvenPermutation (d + 1)

/-- Independent uniform angles and a uniform even permutation. -/
def componentSweepParameterLaw (d : ℕ) :
    ProbabilityMeasure (ComponentSweepRandomness d) :=
  (ProbabilityMeasure.pi fun _ : Fin d ↦ uniformAngle).prod
    (componentFiniteUniformProbability (ComponentEvenPermutation (d + 1)))

/-- Angles together with a permutation of prescribed parity, in the
sampler's original parameter space. -/
def componentParitySweepParameterLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (SweepRandomness d) :=
  (ProbabilityMeasure.pi fun _ : Fin d ↦ uniformAngle).prod
    (componentParityPermutationLaw d hd odd)

theorem componentParitySweepParameterLaw_fair_mixture
    (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (componentParitySweepParameterLaw d hd) =
      sweepParameterLaw d := by
  unfold sweepParameterLaw
  rw [← componentParityPermutationLaw_fair_mixture d hd]
  apply ProbabilityMeasure.toMeasure_injective
  simp [probabilityMixture_toMeasure, componentParitySweepParameterLaw,
    Fintype.univ_bool, Measure.prod_add, Measure.prod_smul_right]

/-- The sampler-space factor law conditioned on permutation parity. -/
def componentParitySweepFactorLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (componentParitySweepParameterLaw d hd odd).map
    (measurable_sweepFactor d).aemeasurable

theorem componentParitySweepFactorLaw_fair_mixture
    (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (componentParitySweepFactorLaw d hd) =
      sweepLaw d := by
  unfold componentParitySweepFactorLaw sweepLaw
  rw [← probabilityMixture_map ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum
    (componentParitySweepParameterLaw d hd) (measurable_sweepFactor d)]
  rw [componentParitySweepParameterLaw_fair_mixture]

/-- The raw sampler factor with prescribed permutation parity. -/
def rawComponentSweepFactor (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (omega : ComponentSweepRandomness d) : OrthogonalMatrix (d + 1) :=
  adjacentSweep d omega.1 *
    permutationOrthogonal (d + 1)
      (componentParityPermutation d hd odd omega.2)

@[simp]
theorem rawComponentSweepFactor_det (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    Matrix.det (rawComponentSweepFactor d hd odd omega).1 =
      if odd then -1 else 1 := by
  change Matrix.det ((adjacentSweep d omega.1).1 *
      (permutationOrthogonal (d + 1)
        (componentParityPermutation d hd odd omega.2)).1) = _
  rw [Matrix.det_mul, adjacentSweep_det,
    permutationOrthogonal_det, one_mul,
    componentParityPermutation_sign]
  cases odd <;> norm_num

theorem measurable_rawComponentSweepFactor (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Measurable (rawComponentSweepFactor d hd odd) := by
  exact ((measurable_adjacentSweep d).comp measurable_fst).mul
    ((measurable_permutationOrthogonal (d + 1)).comp
      ((measurable_componentParityPermutation d hd odd).comp measurable_snd))

theorem continuous_rawComponentSweepFactor (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Continuous (rawComponentSweepFactor d hd odd) := by
  exact ((continuous_adjacentSweep d).comp continuous_fst).mul
    ((continuous_permutationOrthogonal (d + 1)).comp
      ((continuous_componentParityPermutation d hd odd).comp continuous_snd))

/-- Embed the even-coordinate fixed-parity randomness into the sampler's
original angle/permutation parameter space. -/
def componentSweepRandomnessToSweepRandomness
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ComponentSweepRandomness d → SweepRandomness d := fun omega ↦
  (omega.1, componentParityPermutation d hd odd omega.2)

theorem measurable_componentSweepRandomnessToSweepRandomness
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    Measurable (componentSweepRandomnessToSweepRandomness d hd odd) :=
  measurable_fst.prodMk
    ((measurable_componentParityPermutation d hd odd).comp measurable_snd)

theorem componentSweepParameterLaw_map_toSweepRandomness
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    (componentSweepParameterLaw d).map
        (measurable_componentSweepRandomnessToSweepRandomness
          d hd odd).aemeasurable =
      componentParitySweepParameterLaw d hd odd := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [componentSweepParameterLaw, componentParitySweepParameterLaw,
    componentParityPermutationLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod,
    componentSweepRandomnessToSweepRandomness]
  let angleMeasure : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  let evenMeasure : Measure (ComponentEvenPermutation (d + 1)) :=
    componentFiniteUniformProbability (ComponentEvenPermutation (d + 1))
  let parityMap := componentParityPermutation d hd odd
  calc
    Measure.map (fun omega ↦ (omega.1, parityMap omega.2))
        (angleMeasure.prod evenMeasure) =
      Measure.map (Prod.map id parityMap) (angleMeasure.prod evenMeasure) := by
        congr 1
    _ = (Measure.map id angleMeasure).prod
        (Measure.map parityMap evenMeasure) :=
      (Measure.map_prod_map angleMeasure evenMeasure measurable_id
        (measurable_componentParityPermutation d hd odd)).symm
    _ = angleMeasure.prod (Measure.map parityMap evenMeasure) := by
      rw [Measure.map_id]

theorem rawComponentSweepFactor_eq_sweepFactor_toSweepRandomness
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    rawComponentSweepFactor d hd odd omega =
      sweepFactor d (componentSweepRandomnessToSweepRandomness d hd odd omega) := rfl

/-- The fixed-parity factor law in the even-coordinate parameterization. -/
def rawComponentSweepFactorLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (componentSweepParameterLaw d).map
    (measurable_rawComponentSweepFactor d hd odd).aemeasurable

theorem rawComponentSweepFactorLaw_eq_componentParitySweepFactorLaw
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    rawComponentSweepFactorLaw d hd odd =
      componentParitySweepFactorLaw d hd odd := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rawComponentSweepFactorLaw, componentParitySweepFactorLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [← componentSweepParameterLaw_map_toSweepRandomness d hd odd]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_sweepFactor d)
    (measurable_componentSweepRandomnessToSweepRandomness d hd odd)]
  rfl

theorem rawComponentSweepFactorLaw_fair_mixture
    (d : ℕ) (hd : 1 ≤ d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (rawComponentSweepFactorLaw d hd) =
      sweepLaw d := by
  have hfun : rawComponentSweepFactorLaw d hd =
      componentParitySweepFactorLaw d hd := by
    funext odd
    exact rawComponentSweepFactorLaw_eq_componentParitySweepFactorLaw d hd odd
  rw [hfun]
  exact componentParitySweepFactorLaw_fair_mixture d hd

/-- The real sign attached to a parity bit. -/
def componentParitySign (odd : Bool) : ℝ := if odd then -1 else 1

@[simp] theorem componentParitySign_false : componentParitySign false = 1 := rfl
@[simp] theorem componentParitySign_true : componentParitySign true = -1 := rfl

@[simp]
theorem componentParitySign_xor (a b : Bool) :
    componentParitySign (xor a b) =
      componentParitySign a * componentParitySign b := by
  cases a <;> cases b <;> norm_num [componentParitySign]

/-- Every real orthogonal matrix has determinant `1` or `-1`. -/
theorem orthogonalMatrix_det_eq_one_or_neg_one {n : ℕ}
    (A : OrthogonalMatrix n) : A.1.det = 1 ∨ A.1.det = -1 := by
  have horth : A.1 * A.1.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp A.property
  have hdet := congrArg Matrix.det horth
  have hsq : A.1.det * A.1.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using hdet
  exact mul_self_eq_one_iff.mp hsq

/-- The determinant parity of a real orthogonal matrix. -/
def orthogonalMatrixParity {n : ℕ} (A : OrthogonalMatrix n) : Bool :=
  if A.1.det = -1 then true else false

theorem componentParitySign_orthogonalMatrixParity {n : ℕ}
    (A : OrthogonalMatrix n) :
    componentParitySign (orthogonalMatrixParity A) = A.1.det := by
  rcases orthogonalMatrix_det_eq_one_or_neg_one A with hA | hA
  · have hne : A.1.det ≠ -1 := by rw [hA]; norm_num
    rw [orthogonalMatrixParity, if_neg hne, componentParitySign_false, hA]
  · rw [orthogonalMatrixParity, if_pos hA, componentParitySign_true, hA]

theorem orthogonalMatrix_det_eq_componentParitySign {n : ℕ}
    (A : OrthogonalMatrix n) :
    A.1.det = componentParitySign (orthogonalMatrixParity A) :=
  (componentParitySign_orthogonalMatrixParity A).symm

/-- Identity for even parity and one fixed coordinate reflection for odd
parity.  Right multiplication by this matrix corrects either determinant
component into the determinant-one component. -/
def componentParityReflection (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    OrthogonalMatrix (d + 1) :=
  permutationOrthogonal (d + 1)
    (if odd then
      Equiv.swap (componentFirstIndex d) (componentSecondIndex d hd) else 1)

@[simp]
theorem componentParityReflection_false (d : ℕ) (hd : 1 ≤ d) :
    componentParityReflection d hd false = 1 := by
  apply Subtype.ext
  simp [componentParityReflection, permutationOrthogonal]

@[simp]
theorem componentParityReflection_det (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) :
    Matrix.det (componentParityReflection d hd odd).1 =
      componentParitySign odd := by
  cases odd <;>
    simp [componentParityReflection, componentParitySign,
      Equiv.Perm.sign_swap (componentFirstIndex_ne_secondIndex d hd)]

@[simp]
theorem componentParityReflection_sq (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) :
    componentParityReflection d hd odd *
      componentParityReflection d hd odd = 1 := by
  cases odd <;>
    apply Subtype.ext <;>
    simp [componentParityReflection, permutationOrthogonal,
      ← Matrix.permMatrix_mul]

/-- Three parity corrections cancel in the order arising when an input
component is encoded, swept with parity `odd`, and decoded in the output
component `odd xor sigma`. -/
theorem componentParityReflection_cancel_xor (d : ℕ) (hd : 1 ≤ d)
    (sigma odd : Bool) :
    componentParityReflection d hd sigma *
      (componentParityReflection d hd odd *
        componentParityReflection d hd (xor odd sigma)) = 1 := by
  cases sigma <;> cases odd <;>
    simp [componentParityReflection_sq]

theorem componentParityReflection_mul_xor (d : ℕ) (hd : 1 ≤ d)
    (odd sigma : Bool) :
    componentParityReflection d hd odd *
      componentParityReflection d hd (xor odd sigma) =
        componentParityReflection d hd sigma := by
  cases odd <;> cases sigma <;>
    simp [componentParityReflection_sq]

/-- Encode the determinant component selected by `sigma` as a point of the
determinant-one component. -/
def componentParityEncode (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) (componentParitySign sigma)) :
    OrthogonalDetComponent (d + 1) 1 :=
  ⟨U.1 * componentParityReflection d hd sigma, by
    change Matrix.det (U.1.1 * (componentParityReflection d hd sigma).1) = 1
    rw [Matrix.det_mul, U.2, componentParityReflection_det]
    cases sigma <;> norm_num⟩

@[simp]
theorem componentParityEncode_val (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) (componentParitySign sigma)) :
    (componentParityEncode d hd sigma U).1 =
      U.1 * componentParityReflection d hd sigma := rfl

theorem continuous_componentParityEncode (d : ℕ) (hd : 1 ≤ d)
    (sigma : Bool) : Continuous (componentParityEncode d hd sigma) := by
  apply (orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous_iff.mpr
  exact ((orthogonalDetComponent_val_isEmbedding
    (d + 1) (componentParitySign sigma)).continuous).mul continuous_const

theorem measurable_componentParityEncode (d : ℕ) (hd : 1 ≤ d)
    (sigma : Bool) : Measurable (componentParityEncode d hd sigma) :=
  (continuous_componentParityEncode d hd sigma).measurable

/-- Decode a determinant-one point into the ambient orthogonal group with
the determinant parity selected by `sigma`. -/
def componentParityDecodeRealization (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) : OrthogonalMatrix (d + 1) :=
  U.1 * componentParityReflection d hd sigma

theorem continuous_componentParityDecodeRealization (d : ℕ) (hd : 1 ≤ d)
    (sigma : Bool) :
    Continuous (componentParityDecodeRealization d hd sigma) :=
  ((orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous).mul
    continuous_const

theorem measurable_componentParityDecodeRealization (d : ℕ) (hd : 1 ≤ d)
    (sigma : Bool) :
    Measurable (componentParityDecodeRealization d hd sigma) :=
  (continuous_componentParityDecodeRealization d hd sigma).measurable

@[simp]
theorem componentParityDecode_encode (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) (componentParitySign sigma)) :
    componentParityDecodeRealization d hd sigma
      (componentParityEncode d hd sigma U) = U.1 := by
  apply Subtype.ext
  change (U.1.1 * (componentParityReflection d hd sigma).1) *
      (componentParityReflection d hd sigma).1 = U.1.1
  rw [Matrix.mul_assoc]
  have hs := congrArg Subtype.val (componentParityReflection_sq d hd sigma)
  change (componentParityReflection d hd sigma).1 *
      (componentParityReflection d hd sigma).1 = 1 at hs
  rw [hs, Matrix.mul_one]

@[simp]
theorem orthogonalMatrix_det_mul_parityReflection_det
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1)) :
    A.1.det *
      (componentParityReflection d hd (orthogonalMatrixParity A)).1.det = 1 := by
  rw [orthogonalMatrix_det_eq_componentParitySign,
    componentParityReflection_det]
  cases orthogonalMatrixParity A <;> norm_num [componentParitySign]

/-- Correct an arbitrary deterministic orthogonal left factor so it acts on
the determinant-one component. -/
def correctedOrthogonalFactor (d : ℕ) (hd : 1 ≤ d)
    (A : OrthogonalMatrix (d + 1)) :
    OrthogonalDetComponent (d + 1) 1 → OrthogonalDetComponent (d + 1) 1 :=
  componentSandwich A
    (componentParityReflection d hd (orthogonalMatrixParity A))
    (orthogonalMatrix_det_mul_parityReflection_det d hd A)

@[simp]
theorem correctedOrthogonalFactor_val (d : ℕ) (hd : 1 ≤ d)
    (A : OrthogonalMatrix (d + 1))
    (U : OrthogonalDetComponent (d + 1) 1) :
    (correctedOrthogonalFactor d hd A U).1 =
      A * U.1 * componentParityReflection d hd (orthogonalMatrixParity A) := rfl

theorem continuous_correctedOrthogonalFactor (d : ℕ) (hd : 1 ≤ d)
    (A : OrthogonalMatrix (d + 1)) :
    Continuous (correctedOrthogonalFactor d hd A) :=
  continuous_componentSandwich _ _ _

theorem measurable_correctedOrthogonalFactor (d : ℕ) (hd : 1 ≤ d)
    (A : OrthogonalMatrix (d + 1)) :
    Measurable (correctedOrthogonalFactor d hd A) :=
  (continuous_correctedOrthogonalFactor d hd A).measurable

@[simp]
theorem edist_correctedOrthogonalFactor (d : ℕ) (hd : 1 ≤ d)
    (A : OrthogonalMatrix (d + 1))
    (U V : OrthogonalDetComponent (d + 1) 1) :
    edist (correctedOrthogonalFactor d hd A U)
        (correctedOrthogonalFactor d hd A V) = edist U V := by
  simp only [edist_orthogonalDetComponent, componentIntrinsicNNDist,
    correctedOrthogonalFactor_val]
  rw [skewIntrinsicNNDist_mul_right, skewIntrinsicNNDist_mul_left]

/-- An arbitrary deterministic orthogonal insertion, corrected on the right,
as an intrinsic isometry of the determinant-one component. -/
noncomputable def correctedOrthogonalDeterministicIsometry
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1)) :
    DeterministicIsometry (OrthogonalDetComponent (d + 1) 1) where
  toFun := correctedOrthogonalFactor d hd A
  measurable := measurable_correctedOrthogonalFactor d hd A
  edist_eq := edist_correctedOrthogonalFactor d hd A

@[simp]
theorem correctedOrthogonalDeterministicIsometry_apply
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (U : OrthogonalDetComponent (d + 1) 1) :
    correctedOrthogonalDeterministicIsometry d hd A U =
      correctedOrthogonalFactor d hd A U := rfl

/-- Decoding a corrected deterministic factor gives ordinary ambient left
multiplication of the decoded input. -/
theorem componentParityDecode_correctedOrthogonalFactor
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (sigma : Bool) (U : OrthogonalDetComponent (d + 1) 1) :
    componentParityDecodeRealization d hd
        (xor (orthogonalMatrixParity A) sigma)
        (correctedOrthogonalFactor d hd A U) =
      A * componentParityDecodeRealization d hd sigma U := by
  apply Subtype.ext
  change
    (((A.1 * U.1.1) *
        (componentParityReflection d hd (orthogonalMatrixParity A)).1) *
      (componentParityReflection d hd
        (xor (orthogonalMatrixParity A) sigma)).1) =
    A.1 * (U.1.1 * (componentParityReflection d hd sigma).1)
  have hreflect := congrArg Subtype.val
    (componentParityReflection_mul_xor d hd
      (orthogonalMatrixParity A) sigma)
  change (componentParityReflection d hd (orthogonalMatrixParity A)).1 *
      (componentParityReflection d hd
        (xor (orthogonalMatrixParity A) sigma)).1 =
      (componentParityReflection d hd sigma).1 at hreflect
  simp only [Matrix.mul_assoc]
  rw [hreflect]

/-- The corrected deterministic factor decodes to ordinary left
multiplication in the determinant component selected by its output parity. -/
theorem correctedOrthogonalFactor_decode_encode
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) (componentParitySign sigma)) :
    componentParityDecodeRealization d hd
        (xor (orthogonalMatrixParity A) sigma)
        (correctedOrthogonalFactor d hd A
          (componentParityEncode d hd sigma U)) =
      A * U.1 := by
  apply Subtype.ext
  change
    (((A.1 *
        (U.1.1 * (componentParityReflection d hd sigma).1)) *
      (componentParityReflection d hd (orthogonalMatrixParity A)).1) *
      (componentParityReflection d hd
        (xor (orthogonalMatrixParity A) sigma)).1) = A.1 * U.1.1
  have hcancel := congrArg Subtype.val
    (componentParityReflection_cancel_xor d hd sigma
      (orthogonalMatrixParity A))
  change (componentParityReflection d hd sigma).1 *
      ((componentParityReflection d hd (orthogonalMatrixParity A)).1 *
        (componentParityReflection d hd
          (xor (orthogonalMatrixParity A) sigma)).1) = 1 at hcancel
  simp only [Matrix.mul_assoc]
  rw [hcancel, Matrix.mul_one]

/-- Corrected deterministic insertions preserve Haar on the
determinant-one component. -/
theorem correctedOrthogonalFactor_preserves_componentHaar
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1)) :
    (haarProbability (OrthogonalDetComponent (d + 1) 1)).map
        (measurable_correctedOrthogonalFactor d hd A).aemeasurable =
      haarProbability (OrthogonalDetComponent (d + 1) 1) := by
  exact componentHaar_map_sandwich A
    (componentParityReflection d hd (orthogonalMatrixParity A))
    (orthogonalMatrix_det_mul_parityReflection_det d hd A)

/-- A fixed-parity sweep sends determinant `s` to determinant
`componentParitySign odd * s`. -/
def componentSweepStep (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (s : ℝ)
    (p : OrthogonalDetComponent (d + 1) s × ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) (componentParitySign odd * s) :=
  ⟨rawComponentSweepFactor d hd odd p.2 * p.1.1, by
    change Matrix.det
      ((rawComponentSweepFactor d hd odd p.2).1 * p.1.1.1) =
        componentParitySign odd * s
    rw [Matrix.det_mul, rawComponentSweepFactor_det, p.1.2]
    rfl⟩

@[simp]
theorem componentSweepStep_val (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (s : ℝ)
    (p : OrthogonalDetComponent (d + 1) s × ComponentSweepRandomness d) :
    (componentSweepStep d hd odd s p).1 =
      rawComponentSweepFactor d hd odd p.2 * p.1.1 := rfl

theorem continuous_componentSweepStep (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) : Continuous (componentSweepStep d hd odd s) := by
  apply (orthogonalDetComponent_val_isEmbedding
    (d + 1) (componentParitySign odd * s)).continuous_iff.mpr
  exact ((continuous_rawComponentSweepFactor d hd odd).comp continuous_snd).mul
    ((orthogonalDetComponent_val_isEmbedding (d + 1) s).continuous.comp
      continuous_fst)

theorem measurable_componentSweepStep (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) : Measurable (componentSweepStep d hd odd s) :=
  (continuous_componentSweepStep d hd odd s).measurable

/-- Markov kernel of one raw fixed-parity sweep between its source and target
determinant components. -/
noncomputable def componentSweepKernel (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) :
    Kernel (OrthogonalDetComponent (d + 1) s)
      (OrthogonalDetComponent (d + 1) (componentParitySign odd * s)) :=
  (Kernel.id ×ₖ
      Kernel.const (OrthogonalDetComponent (d + 1) s)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))).map
    (componentSweepStep d hd odd s)

noncomputable instance componentSweepKernel_isMarkov (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) : IsMarkovKernel (componentSweepKernel d hd odd s) := by
  unfold componentSweepKernel
  exact Kernel.IsMarkovKernel.map _ (measurable_componentSweepStep d hd odd s)

/-- One fixed input, viewed as a function of the sweep randomness. -/
def componentSweepAt (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (s : ℝ)
    (x : OrthogonalDetComponent (d + 1) s)
    (omega : ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) (componentParitySign odd * s) :=
  componentSweepStep d hd odd s (x, omega)

theorem measurable_componentSweepAt (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (s : ℝ) (x : OrthogonalDetComponent (d + 1) s) :
    Measurable (componentSweepAt d hd odd s x) :=
  (measurable_componentSweepStep d hd odd s).comp
    (measurable_const.prodMk measurable_id)

theorem continuous_componentSweepAt (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (s : ℝ) (x : OrthogonalDetComponent (d + 1) s) :
    Continuous (componentSweepAt d hd odd s x) :=
  (continuous_componentSweepStep d hd odd s).comp
    (continuous_const.prodMk continuous_id)

/-- The point law written directly as a pushforward of the parameter law. -/
def componentSweepPointLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (s : ℝ)
    (x : OrthogonalDetComponent (d + 1) s) :
    ProbabilityMeasure
      (OrthogonalDetComponent (d + 1) (componentParitySign odd * s)) :=
  (componentSweepParameterLaw d).map
    (measurable_componentSweepAt d hd odd s x).aemeasurable

theorem componentSweepKernel_apply (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (s : ℝ) (x : OrthogonalDetComponent (d + 1) s) :
    componentSweepKernel d hd odd s x = componentSweepPointLaw d hd odd s x := by
  rw [componentSweepKernel, Kernel.map_apply _
    (measurable_componentSweepStep d hd odd s), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map
    (measurable_componentSweepStep d hd odd s)
    measurable_prodMk_left]
  simp only [componentSweepPointLaw, Function.comp_def,
    ProbabilityMeasure.toMeasure_map]
  congr 1

@[simp]
theorem componentSweepKernel_pointLaw (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) (x : OrthogonalDetComponent (d + 1) s) :
    LocalToGlobal.kernelPointLaw (componentSweepKernel d hd odd s) x =
      componentSweepPointLaw d hd odd s x := by
  apply ProbabilityMeasure.toMeasure_injective
  exact componentSweepKernel_apply d hd odd s x

/-- Point laws vary weakly continuously with the input matrix. -/
theorem continuous_componentSweepPointLaw (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) :
    Continuous (componentSweepPointLaw d hd odd s) := by
  let kappa := componentSweepParameterLaw d
  let joint : OrthogonalDetComponent (d + 1) s →
      ProbabilityMeasure
        (OrthogonalDetComponent (d + 1) s × ComponentSweepRandomness d) :=
    fun x ↦ (MeasureTheory.diracProba x).prod kappa
  have hjoint : Continuous joint := by
    exact ProbabilityMeasure.continuous_prod.comp
      (MeasureTheory.continuous_diracProba.prodMk continuous_const)
  have hmap : Continuous
      (fun mu : ProbabilityMeasure
          (OrthogonalDetComponent (d + 1) s × ComponentSweepRandomness d) ↦
        mu.map (measurable_componentSweepStep d hd odd s).aemeasurable) :=
    ProbabilityMeasure.continuous_map
      (continuous_componentSweepStep d hd odd s)
  have hfull : Continuous (fun x ↦
      ((MeasureTheory.diracProba x).prod kappa).map
        (measurable_componentSweepStep d hd odd s).aemeasurable) :=
    hmap.comp hjoint
  have heq : componentSweepPointLaw d hd odd s = fun x ↦
      ((MeasureTheory.diracProba x).prod kappa).map
        (measurable_componentSweepStep d hd odd s).aemeasurable := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    simp only [componentSweepPointLaw, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod]
    change Measure.map (componentSweepAt d hd odd s x)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) =
      Measure.map (componentSweepStep d hd odd s)
        ((Measure.dirac x).prod
          (kappa : Measure (ComponentSweepRandomness d)))
    rw [Measure.dirac_prod, Measure.map_map
      (measurable_componentSweepStep d hd odd s) measurable_prodMk_left]
    congr 1
  rw [heq]
  exact hfull

/-- The weak continuity hypothesis consumed by compact kernel-contraction
lifting, in the exact `kernelPointLaw` form. -/
theorem continuous_componentSweepKernel_pointLaw (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) :
    Continuous
      (LocalToGlobal.kernelPointLaw (componentSweepKernel d hd odd s)) := by
  have heq : LocalToGlobal.kernelPointLaw (componentSweepKernel d hd odd s) =
      componentSweepPointLaw d hd odd s := by
    funext x
    exact componentSweepKernel_pointLaw d hd odd s x
  rw [heq]
  exact continuous_componentSweepPointLaw d hd odd s

/-! ## The determinant-one corrected kernel -/

/-- A fixed-parity sweep transported to the determinant-one component.
The right reflection cancels the determinant sign of the raw sweep factor. -/
def correctedComponentSweepStep (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (p : OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) 1 :=
  ⟨(rawComponentSweepFactor d hd odd p.2 * p.1.1) *
      componentParityReflection d hd odd, by
    change Matrix.det
      (((rawComponentSweepFactor d hd odd p.2).1 * p.1.1.1) *
        (componentParityReflection d hd odd).1) = 1
    rw [Matrix.det_mul, Matrix.det_mul, rawComponentSweepFactor_det,
      p.1.2, componentParityReflection_det]
    cases odd <;> norm_num [componentParitySign]⟩

@[simp]
theorem correctedComponentSweepStep_val (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool)
    (p : OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) :
    (correctedComponentSweepStep d hd odd p).1 =
      (rawComponentSweepFactor d hd odd p.2 * p.1.1) *
        componentParityReflection d hd odd := rfl

theorem continuous_correctedComponentSweepStep (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Continuous (correctedComponentSweepStep d hd odd) := by
  apply (orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous_iff.mpr
  exact (((continuous_rawComponentSweepFactor d hd odd).comp continuous_snd).mul
    ((orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous.comp
      continuous_fst)).mul continuous_const

@[simp]
theorem rawComponentSweepFactor_det_mul_componentParityReflection_det
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    (rawComponentSweepFactor d hd odd omega).1.det *
      (componentParityReflection d hd odd).1.det = 1 := by
  rw [rawComponentSweepFactor_det, componentParityReflection_det]
  cases odd <;> norm_num [componentParitySign]

theorem measurable_correctedComponentSweepStep (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Measurable (correctedComponentSweepStep d hd odd) :=
  (continuous_correctedComponentSweepStep d hd odd).measurable

/-- The fixed-parity sweep as an endokernel of the determinant-one
component, after the canonical right-reflection correction. -/
noncomputable def correctedComponentSweepKernel (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) :
    Kernel (OrthogonalDetComponent (d + 1) 1)
      (OrthogonalDetComponent (d + 1) 1) :=
  (Kernel.id ×ₖ
      Kernel.const (OrthogonalDetComponent (d + 1) 1)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))).map
    (correctedComponentSweepStep d hd odd)

noncomputable instance correctedComponentSweepKernel_isMarkov
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    IsMarkovKernel (correctedComponentSweepKernel d hd odd) := by
  unfold correctedComponentSweepKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_correctedComponentSweepStep d hd odd)

/-- One corrected sweep at a fixed determinant-one input. -/
def correctedComponentSweepAt (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1)
    (omega : ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) 1 :=
  correctedComponentSweepStep d hd odd (x, omega)

theorem measurable_correctedComponentSweepAt (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (x : OrthogonalDetComponent (d + 1) 1) :
    Measurable (correctedComponentSweepAt d hd odd x) :=
  (measurable_correctedComponentSweepStep d hd odd).comp
    (measurable_const.prodMk measurable_id)

theorem continuous_correctedComponentSweepAt (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (x : OrthogonalDetComponent (d + 1) 1) :
    Continuous (correctedComponentSweepAt d hd odd x) :=
  (continuous_correctedComponentSweepStep d hd odd).comp
    (continuous_const.prodMk continuous_id)

theorem correctedComponentSweepAt_eq_componentSandwich
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (omega : ComponentSweepRandomness d)
    (x : OrthogonalDetComponent (d + 1) 1) :
    correctedComponentSweepAt d hd odd x omega =
      componentSandwich
        (rawComponentSweepFactor d hd odd omega)
        (componentParityReflection d hd odd)
        (rawComponentSweepFactor_det_mul_componentParityReflection_det
          d hd odd omega) x := by
  apply Subtype.ext
  rfl

/-- Every deterministic realization of the corrected fixed-parity sweep
preserves Haar probability on the determinant-one component. -/
theorem measurePreserving_correctedComponentSweepAt_haar
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    MeasurePreserving (correctedComponentSweepAt d hd odd · omega)
      (haarProbability (OrthogonalDetComponent (d + 1) 1) :
        Measure (OrthogonalDetComponent (d + 1) 1))
      (haarProbability (OrthogonalDetComponent (d + 1) 1) :
        Measure (OrthogonalDetComponent (d + 1) 1)) := by
  have hmeas : Measurable
      (fun x ↦ correctedComponentSweepAt d hd odd x omega) :=
    (measurable_correctedComponentSweepStep d hd odd).comp
      (measurable_id.prodMk measurable_const)
  refine ⟨hmeas, ?_⟩
  have heq : (correctedComponentSweepAt d hd odd · omega) =
      componentSandwich
        (rawComponentSweepFactor d hd odd omega)
        (componentParityReflection d hd odd)
        (rawComponentSweepFactor_det_mul_componentParityReflection_det
          d hd odd omega) := by
    funext x
    exact correctedComponentSweepAt_eq_componentSandwich d hd odd omega x
  rw [heq]
  exact congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_sandwich
      (rawComponentSweepFactor d hd odd omega)
      (componentParityReflection d hd odd)
      (rawComponentSweepFactor_det_mul_componentParityReflection_det
        d hd odd omega))

/-- The corrected point law, directly as a parameter pushforward. -/
def correctedComponentSweepPointLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1) :
    ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1) :=
  (componentSweepParameterLaw d).map
    (measurable_correctedComponentSweepAt d hd odd x).aemeasurable

/-- Pair the corrected outputs from one base parameter and an arbitrary
transformed parameter.  A downstream analytic module can instantiate
`transform` with its triangular angle correction. -/
def correctedComponentCoupledOutput (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (omega : ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) 1 ×
      OrthogonalDetComponent (d + 1) 1 :=
  (correctedComponentSweepAt d hd odd x omega,
    correctedComponentSweepAt d hd odd y (transform omega))

theorem measurable_correctedComponentCoupledOutput
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    {transform : ComponentSweepRandomness d → ComponentSweepRandomness d}
    (htransform : Measurable transform) :
    Measurable (correctedComponentCoupledOutput d hd odd x y transform) :=
  (measurable_correctedComponentSweepAt d hd odd x).prodMk
    ((measurable_correctedComponentSweepAt d hd odd y).comp htransform)

/-- Sharing the base randomness and applying any measure-preserving
parameter transform on the second side gives a coupling of the two corrected
point laws. -/
noncomputable def correctedComponentSweepCouplingOfMeasurePreserving
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (htransform : MeasurePreserving transform
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) :
    Coupling (correctedComponentSweepPointLaw d hd odd x)
      (correctedComponentSweepPointLaw d hd odd y) where
  joint := (componentSweepParameterLaw d).map
    (measurable_correctedComponentCoupledOutput d hd odd x y
      htransform.measurable).aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst
      (measurable_correctedComponentCoupledOutput d hd odd x y
        htransform.measurable)]
    rfl
  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd
      (measurable_correctedComponentCoupledOutput d hd odd x y
        htransform.measurable)]
    change Measure.map
        (correctedComponentSweepAt d hd odd y ∘ transform)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) =
      Measure.map (correctedComponentSweepAt d hd odd y)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
    rw [← Measure.map_map
      (measurable_correctedComponentSweepAt d hd odd y)
      htransform.measurable, htransform.map_eq]

/-- Exact quadratic cost formula for the generic transformed-randomness
coupling. -/
theorem correctedComponentSweepCouplingOfMeasurePreserving_pCost_two
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (htransform : MeasurePreserving transform
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) :
    (correctedComponentSweepCouplingOfMeasurePreserving
        d hd odd x y transform htransform).pCost 2 =
      ∫⁻ omega, edist
          (correctedComponentSweepAt d hd odd x omega)
          (correctedComponentSweepAt d hd odd y (transform omega)) ^ 2
        ∂(componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ 2 ∂Measure.map
      (correctedComponentCoupledOutput d hd odd x y transform)
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) = _
  rw [lintegral_map (measurable_edist.pow_const 2)
    (measurable_correctedComponentCoupledOutput d hd odd x y
      htransform.measurable)]
  rfl

/-- Wasserstein bound supplied by the generic transformed-randomness
coupling. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_le_of_measurePreserving
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (htransform : MeasurePreserving transform
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) :
    wasserstein 2 (correctedComponentSweepPointLaw d hd odd x)
        (correctedComponentSweepPointLaw d hd odd y) ≤
      (∫⁻ omega, edist
          (correctedComponentSweepAt d hd odd x omega)
          (correctedComponentSweepAt d hd odd y (transform omega)) ^ 2
        ∂(componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) ^
          ((2 : ℝ)⁻¹) := by
  have h := wasserstein_le_of_coupling 2 (by norm_num)
    (correctedComponentSweepCouplingOfMeasurePreserving
      d hd odd x y transform htransform)
  rw [correctedComponentSweepCouplingOfMeasurePreserving_pCost_two] at h
  convert h using 1 <;> norm_num

theorem correctedComponentSweepKernel_apply (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (x : OrthogonalDetComponent (d + 1) 1) :
    correctedComponentSweepKernel d hd odd x =
      correctedComponentSweepPointLaw d hd odd x := by
  rw [correctedComponentSweepKernel, Kernel.map_apply _
    (measurable_correctedComponentSweepStep d hd odd), Kernel.prod_apply,
    Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map
    (measurable_correctedComponentSweepStep d hd odd)
    measurable_prodMk_left]
  simp only [correctedComponentSweepPointLaw, Function.comp_def,
    ProbabilityMeasure.toMeasure_map]
  congr 1

/-- Acting by the corrected kernel is independent sampling of the input law
and one fixed-parity sweep parameter, followed by the corrected step map. -/
theorem markovKernelAction_correctedComponentSweepKernel
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    markovKernelAction (correctedComponentSweepKernel d hd odd) mu =
      (mu.prod (componentSweepParameterLaw d)).map
        (measurable_correctedComponentSweepStep d hd odd).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change (correctedComponentSweepKernel d hd odd) ∘ₘ
      (mu : Measure (OrthogonalDetComponent (d + 1) 1)) = _
  rw [correctedComponentSweepKernel]
  rw [← Measure.map_comp]
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  rfl
  exact measurable_correctedComponentSweepStep d hd odd

/-- Each corrected fixed-parity kernel preserves normalized Haar probability
on the determinant-one component. -/
theorem correctedComponentSweepKernel_preserves_componentHaar
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    markovKernelAction (correctedComponentSweepKernel d hd odd)
        (haarProbability (OrthogonalDetComponent (d + 1) 1)) =
      haarProbability (OrthogonalDetComponent (d + 1) 1) := by
  rw [markovKernelAction_correctedComponentSweepKernel]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  let H : Measure (OrthogonalDetComponent (d + 1) 1) :=
    haarProbability (OrthogonalDetComponent (d + 1) 1)
  let P : Measure (ComponentSweepRandomness d) := componentSweepParameterLaw d
  let flippedOutput :
      ComponentSweepRandomness d × OrthogonalDetComponent (d + 1) 1 →
        OrthogonalDetComponent (d + 1) 1 := fun p ↦
    correctedComponentSweepAt d hd odd p.2 p.1
  have hflipped : Measurable flippedOutput := by
    exact (measurable_correctedComponentSweepStep d hd odd).comp
      (measurable_snd.prodMk measurable_fst)
  have hskew : MeasurePreserving
      (fun p : ComponentSweepRandomness d ×
          OrthogonalDetComponent (d + 1) 1 ↦ (p.1, flippedOutput p))
      (P.prod H) (P.prod H) := by
    refine (MeasurePreserving.id P).skew_product
      (g := fun omega x ↦ correctedComponentSweepAt d hd odd x omega)
      hflipped ?_
    exact Filter.Eventually.of_forall fun omega ↦
      (measurePreserving_correctedComponentSweepAt_haar
        d hd odd omega).map_eq
  have hsnd : MeasurePreserving Prod.snd (P.prod H) H :=
    measurePreserving_snd
  have hout : MeasurePreserving flippedOutput (P.prod H) H := by
    have h := hsnd.comp hskew
    simpa [flippedOutput, Function.comp_def] using h
  have hswap : MeasurePreserving Prod.swap (H.prod P) (P.prod H) :=
    Measure.measurePreserving_swap
  have htotal := hout.comp hswap
  have hfun : correctedComponentSweepStep d hd odd =
      flippedOutput ∘ Prod.swap := by
    funext p
    rfl
  change Measure.map (correctedComponentSweepStep d hd odd) (H.prod P) = H
  rw [hfun]
  exact htotal.map_eq

@[simp]
theorem correctedComponentSweepKernel_pointLaw (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (x : OrthogonalDetComponent (d + 1) 1) :
    LocalToGlobal.kernelPointLaw (correctedComponentSweepKernel d hd odd) x =
      correctedComponentSweepPointLaw d hd odd x := by
  apply ProbabilityMeasure.toMeasure_injective
  exact correctedComponentSweepKernel_apply d hd odd x

/-- The corrected point laws vary weakly continuously. -/
theorem continuous_correctedComponentSweepPointLaw (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) : Continuous (correctedComponentSweepPointLaw d hd odd) := by
  let kappa := componentSweepParameterLaw d
  let joint : OrthogonalDetComponent (d + 1) 1 →
      ProbabilityMeasure
        (OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) :=
    fun x ↦ (MeasureTheory.diracProba x).prod kappa
  have hjoint : Continuous joint := by
    exact ProbabilityMeasure.continuous_prod.comp
      (MeasureTheory.continuous_diracProba.prodMk continuous_const)
  have hmap : Continuous
      (fun mu : ProbabilityMeasure
          (OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) ↦
        mu.map (measurable_correctedComponentSweepStep d hd odd).aemeasurable) :=
    ProbabilityMeasure.continuous_map
      (continuous_correctedComponentSweepStep d hd odd)
  have hfull : Continuous (fun x ↦
      ((MeasureTheory.diracProba x).prod kappa).map
        (measurable_correctedComponentSweepStep d hd odd).aemeasurable) :=
    hmap.comp hjoint
  have heq : correctedComponentSweepPointLaw d hd odd = fun x ↦
      ((MeasureTheory.diracProba x).prod kappa).map
        (measurable_correctedComponentSweepStep d hd odd).aemeasurable := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    simp only [correctedComponentSweepPointLaw, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod]
    change Measure.map (correctedComponentSweepAt d hd odd x)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) =
      Measure.map (correctedComponentSweepStep d hd odd)
        ((Measure.dirac x).prod
          (kappa : Measure (ComponentSweepRandomness d)))
    rw [Measure.dirac_prod, Measure.map_map
      (measurable_correctedComponentSweepStep d hd odd)
      measurable_prodMk_left]
    congr 1
  rw [heq]
  exact hfull

/-- Weak continuity in the exact `kernelPointLaw` form used by the compact
kernel-contraction theorem. -/
theorem continuous_correctedComponentSweepKernel_pointLaw
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) :
    Continuous
      (LocalToGlobal.kernelPointLaw (correctedComponentSweepKernel d hd odd)) := by
  have heq :
      LocalToGlobal.kernelPointLaw (correctedComponentSweepKernel d hd odd) =
        correctedComponentSweepPointLaw d hd odd := by
    funext x
    exact correctedComponentSweepKernel_pointLaw d hd odd x
  rw [heq]
  exact continuous_correctedComponentSweepPointLaw d hd odd

/-- The two corrected fixed-parity Markov kernels, packaged with optimal
compact couplings of their output laws. -/
noncomputable def correctedComponentParityCouplingKernel
    (d : ℕ) (hd : 1 ≤ d) :
    ParityCouplingKernel (OrthogonalDetComponent (d + 1) 1) where
  law odd := markovKernelAction (correctedComponentSweepKernel d hd odd)
  lift odd {_ _} _ := compactOptimalCoupling _ _

@[simp]
theorem correctedComponentParityCouplingKernel_law
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    (correctedComponentParityCouplingKernel d hd).law odd mu =
      markovKernelAction (correctedComponentSweepKernel d hd odd) mu := rfl

@[simp]
theorem correctedComponentParityCouplingKernel_lift_pCost
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    {mu nu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)}
    (pi : Coupling mu nu) :
    ((correctedComponentParityCouplingKernel d hd).lift odd pi).pCost 2 =
      optimalCost 2
        (markovKernelAction (correctedComponentSweepKernel d hd odd) mu)
        (markovKernelAction (correctedComponentSweepKernel d hd odd) nu) := by
  exact compactOptimalCoupling_pCost _ _

/-- Forgetting the determinant proof is a continuous realization into the
orthogonal group. -/
def componentRealization (N : ℕ) (s : ℝ) :
    OrthogonalDetComponent N s → OrthogonalMatrix N := Subtype.val

theorem continuous_componentRealization (N : ℕ) (s : ℝ) :
    Continuous (componentRealization N s) :=
  (orthogonalDetComponent_val_isEmbedding N s).continuous

theorem measurable_componentRealization (N : ℕ) (s : ℝ) :
    Measurable (componentRealization N s) :=
  (continuous_componentRealization N s).measurable

/-- Raw group-valued output for one fixed input. -/
def rawComponentSweepAt (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x : OrthogonalMatrix (d + 1)) (omega : ComponentSweepRandomness d) :
    OrthogonalMatrix (d + 1) :=
  rawComponentSweepFactor d hd odd omega * x

theorem measurable_rawComponentSweepAt (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (x : OrthogonalMatrix (d + 1)) :
    Measurable (rawComponentSweepAt d hd odd x) :=
  (measurable_rawComponentSweepFactor d hd odd).mul measurable_const

theorem continuous_rawComponentSweepAt (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (x : OrthogonalMatrix (d + 1)) :
    Continuous (rawComponentSweepAt d hd odd x) :=
  (continuous_rawComponentSweepFactor d hd odd).mul continuous_const

/-- Decoding a corrected fixed-parity sweep gives raw left multiplication of
the decoded input. -/
theorem componentParityDecode_correctedComponentSweepAt
    (d : ℕ) (hd : 1 ≤ d) (odd sigma : Bool)
    (z : OrthogonalDetComponent (d + 1) 1)
    (omega : ComponentSweepRandomness d) :
    componentParityDecodeRealization d hd (xor odd sigma)
        (correctedComponentSweepAt d hd odd z omega) =
      rawComponentSweepFactor d hd odd omega *
        componentParityDecodeRealization d hd sigma z := by
  apply Subtype.ext
  change
    (((rawComponentSweepFactor d hd odd omega).1 * z.1.1) *
        (componentParityReflection d hd odd).1) *
      (componentParityReflection d hd (xor odd sigma)).1 =
    (rawComponentSweepFactor d hd odd omega).1 *
      (z.1.1 * (componentParityReflection d hd sigma).1)
  have hreflect := congrArg Subtype.val
    (componentParityReflection_mul_xor d hd odd sigma)
  change (componentParityReflection d hd odd).1 *
      (componentParityReflection d hd (xor odd sigma)).1 =
        (componentParityReflection d hd sigma).1 at hreflect
  simp only [Matrix.mul_assoc]
  rw [hreflect]

/-- Encoding an input component, applying the corrected determinant-one
sweep, and decoding in the output component realizes exactly the original
raw sweep. -/
theorem correctedComponentSweep_decode_encode (d : ℕ) (hd : 1 ≤ d)
    (odd sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) (componentParitySign sigma))
    (omega : ComponentSweepRandomness d) :
    componentParityDecodeRealization d hd (xor odd sigma)
        (correctedComponentSweepAt d hd odd
          (componentParityEncode d hd sigma U) omega) =
      rawComponentSweepAt d hd odd U.1 omega := by
  apply Subtype.ext
  change
    ((((rawComponentSweepFactor d hd odd omega).1 *
        (U.1.1 * (componentParityReflection d hd sigma).1)) *
      (componentParityReflection d hd odd).1) *
      (componentParityReflection d hd (xor odd sigma)).1) =
        (rawComponentSweepFactor d hd odd omega).1 * U.1.1
  have hcancel := congrArg Subtype.val
    (componentParityReflection_cancel_xor d hd sigma odd)
  change (componentParityReflection d hd sigma).1 *
      ((componentParityReflection d hd odd).1 *
        (componentParityReflection d hd (xor odd sigma)).1) = 1 at hcancel
  simp only [Matrix.mul_assoc]
  rw [hcancel, Matrix.mul_one]

/-- Raw fixed-parity point law in the ambient orthogonal group. -/
def rawComponentSweepPointLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (x : OrthogonalMatrix (d + 1)) : ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (componentSweepParameterLaw d).map
    (measurable_rawComponentSweepAt d hd odd x).aemeasurable

/-- The corrected point law, decoded according to the output parity, is
exactly the raw fixed-parity sweep law of the original component input. -/
theorem correctedComponentSweepPointLaw_map_decode (d : ℕ) (hd : 1 ≤ d)
    (odd sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) (componentParitySign sigma)) :
    (correctedComponentSweepPointLaw d hd odd
        (componentParityEncode d hd sigma U)).map
        (measurable_componentParityDecodeRealization d hd (xor odd sigma)).aemeasurable =
      rawComponentSweepPointLaw d hd odd U.1 := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [correctedComponentSweepPointLaw, rawComponentSweepPointLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map
    (measurable_componentParityDecodeRealization d hd (xor odd sigma))
    (measurable_correctedComponentSweepAt d hd odd
      (componentParityEncode d hd sigma U))]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun omega ↦
    correctedComponentSweep_decode_encode d hd odd sigma U omega

/-- The component point law realizes exactly as the sampler's raw
fixed-parity left-multiplication law. -/
theorem componentSweepPointLaw_map_realization (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) (x : OrthogonalDetComponent (d + 1) s) :
    (componentSweepPointLaw d hd odd s x).map
        (measurable_componentRealization
          (d + 1) (componentParitySign odd * s)).aemeasurable =
      rawComponentSweepPointLaw d hd odd x.1 := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [componentSweepPointLaw, rawComponentSweepPointLaw,
    ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map
    (measurable_componentRealization
      (d + 1) (componentParitySign odd * s))
    (measurable_componentSweepAt d hd odd s x)]
  rfl

/-- Ambient group-valued output as a function of an input component point and
one sweep parameter. -/
def realizedComponentSweepOutput (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (s : ℝ)
    (p : OrthogonalDetComponent (d + 1) s × ComponentSweepRandomness d) :
    OrthogonalMatrix (d + 1) :=
  rawComponentSweepFactor d hd odd p.2 * p.1.1

theorem measurable_realizedComponentSweepOutput (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) :
    Measurable (realizedComponentSweepOutput d hd odd s) :=
  ((measurable_rawComponentSweepFactor d hd odd).comp measurable_snd).mul
    ((measurable_componentRealization (d + 1) s).comp measurable_fst)

theorem continuous_realizedComponentSweepOutput (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (s : ℝ) :
    Continuous (realizedComponentSweepOutput d hd odd s) :=
  ((continuous_rawComponentSweepFactor d hd odd).comp continuous_snd).mul
    ((continuous_componentRealization (d + 1) s).comp continuous_fst)

/-- The ambient law obtained by sampling an input component law and an
independent fixed-parity sweep. -/
def realizedComponentSweepLaw (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (s : ℝ)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) s)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (mu.prod (componentSweepParameterLaw d)).map
    (measurable_realizedComponentSweepOutput d hd odd s).aemeasurable

/-- Acting by the heterogeneous component kernel and then forgetting the
determinant proof is exactly independent sampling of the input and sweep
parameters. -/
theorem markovKernelAction_componentSweepKernel_map_realization
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (s : ℝ)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) s)) :
    (markovKernelAction (componentSweepKernel d hd odd s) mu).map
        (measurable_componentRealization
          (d + 1) (componentParitySign odd * s)).aemeasurable =
      realizedComponentSweepLaw d hd odd s mu := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map
      (componentRealization (d + 1) (componentParitySign odd * s))
      ((componentSweepKernel d hd odd s) ∘ₘ
        (mu : Measure (OrthogonalDetComponent (d + 1) s))) = _
  rw [componentSweepKernel]
  rw [← Measure.map_comp]
  rw [Measure.map_map
    (measurable_componentRealization
      (d + 1) (componentParitySign odd * s))
    (measurable_componentSweepStep d hd odd s)]
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  simp only [realizedComponentSweepLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  congr 1
  exact measurable_componentSweepStep d hd odd s

/-! ## Exact sampler-law recurrence -/

/-- Apply an independent random left factor to a group-valued probability
law.  This lower-level version is available without importing `MainUpper`. -/
def samplerRandomLeftLaw {G : Type*} [MeasurableSpace G] [Group G]
    [MeasurableMul₂ G] (kappa mu : ProbabilityMeasure G) :
    ProbabilityMeasure G :=
  (kappa.prod mu).map measurable_mul.aemeasurable

/-- Deterministic left multiplication on the ambient orthogonal group. -/
def samplerLeftMul (n : ℕ) (a : OrthogonalMatrix (n + 1)) :
    OrthogonalMatrix (n + 1) → OrthogonalMatrix (n + 1) := fun x ↦ a * x

theorem measurable_samplerLeftMul (n : ℕ) (a : OrthogonalMatrix (n + 1)) :
    Measurable (samplerLeftMul n a) :=
  measurable_const.mul measurable_id

/-- Realize a determinant-one law in the ambient determinant component
selected by `sigma`. -/
def decodedComponentLaw (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  mu.map (measurable_componentParityDecodeRealization d hd sigma).aemeasurable

/-- Law-level deterministic decode identity. -/
theorem decodedComponentLaw_map_correctedOrthogonalFactor
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (sigma : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentLaw d hd (xor (orthogonalMatrixParity A) sigma)
        (mu.map (measurable_correctedOrthogonalFactor d hd A).aemeasurable) =
      (decodedComponentLaw d hd sigma mu).map
        (measurable_samplerLeftMul d A).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [decodedComponentLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map
    (measurable_componentParityDecodeRealization d hd
      (xor (orthogonalMatrixParity A) sigma))
    (measurable_correctedOrthogonalFactor d hd A)]
  rw [Measure.map_map (measurable_samplerLeftMul d A)
    (measurable_componentParityDecodeRealization d hd sigma)]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun U ↦
    componentParityDecode_correctedOrthogonalFactor d hd A sigma U

/-- A fixed corrected parity sweep realizes as random left multiplication by
the corresponding fixed-parity raw factor law. -/
theorem markovKernelAction_correctedComponentSweepKernel_map_decode
    (d : ℕ) (hd : 1 ≤ d) (odd sigma : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    (markovKernelAction (correctedComponentSweepKernel d hd odd) mu).map
        (measurable_componentParityDecodeRealization
          d hd (xor odd sigma)).aemeasurable =
      samplerRandomLeftLaw (rawComponentSweepFactorLaw d hd odd)
        (decodedComponentLaw d hd sigma mu) := by
  rw [markovKernelAction_correctedComponentSweepKernel]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [samplerRandomLeftLaw, decodedComponentLaw,
    rawComponentSweepFactorLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map
    (measurable_componentParityDecodeRealization d hd (xor odd sigma))
    (measurable_correctedComponentSweepStep d hd odd)]
  rw [Measure.map_prod_map _ _
    (measurable_rawComponentSweepFactor d hd odd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rw [Measure.map_map measurable_mul
    ((measurable_rawComponentSweepFactor d hd odd).prodMap
      (measurable_componentParityDecodeRealization d hd sigma))]
  have hswap : Measure.map Prod.swap
      ((mu : Measure (OrthogonalDetComponent (d + 1) 1)).prod
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) =
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)).prod
        (mu : Measure (OrthogonalDetComponent (d + 1) 1)) :=
    Measure.prod_swap
  rw [← hswap]
  rw [Measure.map_map
    (measurable_mul.comp
      ((measurable_rawComponentSweepFactor d hd odd).prodMap
        (measurable_componentParityDecodeRealization d hd sigma)))
    measurable_swap]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun p ↦ by
    simpa [Function.comp_def, correctedComponentSweepAt] using
      componentParityDecode_correctedComponentSweepAt
        d hd odd sigma p.1 p.2

/-- Realize a label-indexed family of determinant-one laws and mix it with
the supplied component weights. -/
def decodedComponentMixture (d : ℕ) (hd : 1 ≤ d)
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  probabilityMixture weight hweight
    (fun sigma ↦ decodedComponentLaw d hd sigma (law sigma))

theorem samplerRandomLeftLaw_fair_mixture
    {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
    (kappa : Bool → ProbabilityMeasure G) (mu : ProbabilityMeasure G) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (fun odd ↦ samplerRandomLeftLaw (kappa odd) mu) =
      samplerRandomLeftLaw
        (probabilityMixture ParityCouplingKernel.fairWeight
          ParityCouplingKernel.fairWeight_sum kappa) mu := by
  unfold samplerRandomLeftLaw
  rw [← probabilityMixture_map ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum (fun odd ↦ (kappa odd).prod mu)
    measurable_mul]
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probabilityMixture_toMeasure, ProbabilityMeasure.toMeasure_prod,
    Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton]
  rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]

theorem samplerRandomLeftLaw_rawComponentSweepFactorLaw_fair_mixture
    (d : ℕ) (hd : 1 ≤ d)
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (fun odd ↦ samplerRandomLeftLaw
          (rawComponentSweepFactorLaw d hd odd) mu) =
      samplerRandomLeftLaw (sweepLaw d) mu := by
  rw [samplerRandomLeftLaw_fair_mixture,
    rawComponentSweepFactorLaw_fair_mixture]

theorem probabilityMixture_fair_xor (sigma : Bool)
    {X : Type*} [MeasurableSpace X] (law : Bool → ProbabilityMeasure X) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (fun odd ↦ law (xor odd sigma)) =
      probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum law := by
  cases sigma
  · rfl
  · apply ProbabilityMeasure.toMeasure_injective
    simp only [probabilityMixture_toMeasure, Fintype.univ_bool,
      Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_singleton]
    simp [ParityCouplingKernel.fairWeight, add_comm]

/-- For one fixed input label, mixing the corrected parities over the fair
output label realizes exactly one unconditional sampler sweep. -/
theorem decodedComponentLaw_fair_correctedSweep
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (fun omega ↦ decodedComponentLaw d hd omega
          (markovKernelAction
            (correctedComponentSweepKernel d hd (xor omega sigma)) mu)) =
      samplerRandomLeftLaw (sweepLaw d)
        (decodedComponentLaw d hd sigma mu) := by
  have hterm : (fun omega ↦ decodedComponentLaw d hd omega
      (markovKernelAction
        (correctedComponentSweepKernel d hd (xor omega sigma)) mu)) =
      (fun omega ↦ samplerRandomLeftLaw
        (rawComponentSweepFactorLaw d hd (xor omega sigma))
        (decodedComponentLaw d hd sigma mu)) := by
    funext omega
    have hout : xor (xor omega sigma) sigma = omega := by
      cases omega <;> cases sigma <;> decide
    simpa only [decodedComponentLaw, hout] using
      (markovKernelAction_correctedComponentSweepKernel_map_decode
        d hd (xor omega sigma) sigma mu)
  rw [hterm]
  rw [probabilityMixture_fair_xor sigma
    (fun odd ↦ samplerRandomLeftLaw
      (rawComponentSweepFactorLaw d hd odd)
      (decodedComponentLaw d hd sigma mu))]
  exact samplerRandomLeftLaw_rawComponentSweepFactorLaw_fair_mixture
    d hd (decodedComponentLaw d hd sigma mu)

/-- Two finite Boolean mixtures commute. -/
theorem probabilityMixture_bool_comm
    {X : Type*} [MeasurableSpace X]
    (wa wb : Bool → ℝ≥0) (hwa : ∑ a, wa a = 1) (hwb : ∑ b, wb b = 1)
    (law : Bool → Bool → ProbabilityMeasure X) :
    probabilityMixture wa hwa
        (fun a ↦ probabilityMixture wb hwb (law a)) =
      probabilityMixture wb hwb
        (fun b ↦ probabilityMixture wa hwa (fun a ↦ law a b)) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probabilityMixture_toMeasure, Fintype.univ_bool,
    Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_singleton]
  module

/-- Random left multiplication distributes over a Boolean mixture of input
laws. -/
theorem probabilityMixture_samplerRandomLeftLaw
    {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (kappa : ProbabilityMeasure G) (law : Bool → ProbabilityMeasure G) :
    probabilityMixture weight hweight
        (fun sigma ↦ samplerRandomLeftLaw kappa (law sigma)) =
      samplerRandomLeftLaw kappa (probabilityMixture weight hweight law) := by
  unfold samplerRandomLeftLaw
  rw [← probabilityMixture_map weight hweight
    (fun sigma ↦ kappa.prod (law sigma)) measurable_mul]
  congr 1
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probabilityMixture_toMeasure, ProbabilityMeasure.toMeasure_prod,
    Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton]
  rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]

/-- Output-label family obtained from an input-label family by one fair
corrected sweep. -/
def correctedFullSweepLawFamily (d : ℕ) (hd : 1 ≤ d)
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1))
    (omega : Bool) : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1) :=
  probabilityMixture weight hweight (fun sigma ↦
    markovKernelAction
      (correctedComponentSweepKernel d hd (xor omega sigma)) (law sigma))

/-- Label-aware realization of a full fair corrected sweep is exactly random
left multiplication by the sampler's unconditional sweep law. -/
theorem decodedComponentMixture_correctedFullSweepLawFamily
    (d : ℕ) (hd : 1 ≤ d)
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (correctedFullSweepLawFamily d hd weight hweight law) =
      samplerRandomLeftLaw (sweepLaw d)
        (decodedComponentMixture d hd weight hweight law) := by
  unfold decodedComponentMixture
  have hdecode (omega : Bool) :
      decodedComponentLaw d hd omega
          (correctedFullSweepLawFamily d hd weight hweight law omega) =
        probabilityMixture weight hweight (fun sigma ↦
          decodedComponentLaw d hd omega
            (markovKernelAction
              (correctedComponentSweepKernel d hd (xor omega sigma))
              (law sigma))) := by
    unfold decodedComponentLaw correctedFullSweepLawFamily
    exact probabilityMixture_map weight hweight _
      (measurable_componentParityDecodeRealization d hd omega)
  have houter :
      (fun omega ↦ decodedComponentLaw d hd omega
        (correctedFullSweepLawFamily d hd weight hweight law omega)) =
      (fun omega ↦ probabilityMixture weight hweight (fun sigma ↦
        decodedComponentLaw d hd omega
          (markovKernelAction
            (correctedComponentSweepKernel d hd (xor omega sigma))
            (law sigma)))) := by
    funext omega
    exact hdecode omega
  rw [houter]
  rw [probabilityMixture_bool_comm
    ParityCouplingKernel.fairWeight weight
    ParityCouplingKernel.fairWeight_sum hweight]
  have hinner :
      (fun sigma ↦ probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (fun omega ↦
          decodedComponentLaw d hd omega
            (markovKernelAction
              (correctedComponentSweepKernel d hd (xor omega sigma))
              (law sigma)))) =
      (fun sigma ↦ samplerRandomLeftLaw (sweepLaw d)
        (decodedComponentLaw d hd sigma (law sigma))) := by
    funext sigma
    exact decodedComponentLaw_fair_correctedSweep d hd sigma (law sigma)
  rw [hinner]
  exact probabilityMixture_samplerRandomLeftLaw weight hweight
    (sweepLaw d) (fun sigma ↦ decodedComponentLaw d hd sigma (law sigma))

/-- Left-marginal specialization to the abstract full-sweep pair. -/
theorem decodedComponentMixture_fullSweepPair_left
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        ((correctedComponentParityCouplingKernel d hd).fullSweepPair L).left =
      samplerRandomLeftLaw (sweepLaw d)
        (decodedComponentMixture d hd L.weight L.weight_sum L.left) := by
  change decodedComponentMixture d hd ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum
      (correctedFullSweepLawFamily d hd L.weight L.weight_sum L.left) = _
  exact decodedComponentMixture_correctedFullSweepLawFamily
    d hd L.weight L.weight_sum L.left

/-- Right-marginal specialization to the abstract full-sweep pair. -/
theorem decodedComponentMixture_fullSweepPair_right
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        ((correctedComponentParityCouplingKernel d hd).fullSweepPair L).right =
      samplerRandomLeftLaw (sweepLaw d)
        (decodedComponentMixture d hd L.weight L.weight_sum L.right) := by
  change decodedComponentMixture d hd ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum
      (correctedFullSweepLawFamily d hd L.weight L.weight_sum L.right) = _
  exact decodedComponentMixture_correctedFullSweepLawFamily
    d hd L.weight L.weight_sum L.right

/-- Reindexing both the weights and laws of a Boolean mixture by the same
parity toggle does not change the mixture. -/
theorem probabilityMixture_xor_relabel
    {X : Type*} [MeasurableSpace X]
    (parity : Bool) (weight : Bool → ℝ≥0)
    (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure X) :
    probabilityMixture (fun omega ↦ weight (xor parity omega))
        (by
          cases parity <;>
            simpa [Fintype.univ_bool, add_comm] using hweight)
        (fun omega ↦ law (xor parity omega)) =
      probabilityMixture weight hweight law := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probabilityMixture_toMeasure, Fintype.univ_bool,
    Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_singleton]
  cases parity
  · rfl
  · simp only [Bool.true_xor, Bool.not_false, Bool.not_true]
    ac_rfl

/-- Correct every determinant-one conditional by an ambient factor and
simultaneously relabel its determinant component.  Label-aware realization
then becomes ordinary ambient left multiplication. -/
theorem decodedComponentMixture_map_correctedOrthogonalFactor_relabel
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd
        (fun omega ↦ weight (xor (orthogonalMatrixParity A) omega))
        (by
          cases orthogonalMatrixParity A <;>
            simpa [Fintype.univ_bool, add_comm] using hweight)
        (fun omega ↦
          (law (xor (orthogonalMatrixParity A) omega)).map
            (measurable_correctedOrthogonalFactor d hd A).aemeasurable) =
      (decodedComponentMixture d hd weight hweight law).map
        (measurable_samplerLeftMul d A).aemeasurable := by
  unfold decodedComponentMixture
  let parity := orthogonalMatrixParity A
  have hterm :
      (fun omega ↦ decodedComponentLaw d hd omega
        ((law (xor parity omega)).map
          (measurable_correctedOrthogonalFactor d hd A).aemeasurable)) =
      (fun omega ↦ (decodedComponentLaw d hd (xor parity omega)
        (law (xor parity omega))).map
          (measurable_samplerLeftMul d A).aemeasurable) := by
    funext omega
    have hcancel : xor parity (xor parity omega) = omega := by
      cases parity <;> cases omega <;> decide
    have h := decodedComponentLaw_map_correctedOrthogonalFactor
      d hd A (xor parity omega) (law (xor parity omega))
    change decodedComponentLaw d hd (xor parity (xor parity omega))
        ((law (xor parity omega)).map
          (measurable_correctedOrthogonalFactor d hd A).aemeasurable) =
      (decodedComponentLaw d hd (xor parity omega)
        (law (xor parity omega))).map
          (measurable_samplerLeftMul d A).aemeasurable at h
    simpa only [hcancel] using h
  change probabilityMixture (fun omega ↦ weight (xor parity omega)) _
      (fun omega ↦ decodedComponentLaw d hd omega
        ((law (xor parity omega)).map
          (measurable_correctedOrthogonalFactor d hd A).aemeasurable)) = _
  rw [hterm]
  rw [probabilityMixture_xor_relabel parity weight hweight
    (fun sigma ↦ (decodedComponentLaw d hd sigma (law sigma)).map
      (measurable_samplerLeftMul d A).aemeasurable)]
  exact (probabilityMixture_map weight hweight
    (fun sigma ↦ decodedComponentLaw d hd sigma (law sigma))
    (measurable_samplerLeftMul d A)).symm

/-- Left-law specialization of deterministic correction and relabeling. -/
theorem decodedComponentMixture_applyPairRelabel_left
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd
        ((correctedOrthogonalDeterministicIsometry d hd A).applyPairRelabel
          (orthogonalMatrixParity A) L).weight
        ((correctedOrthogonalDeterministicIsometry d hd A).applyPairRelabel
          (orthogonalMatrixParity A) L).weight_sum
        ((correctedOrthogonalDeterministicIsometry d hd A).applyPairRelabel
          (orthogonalMatrixParity A) L).left =
      (decodedComponentMixture d hd L.weight L.weight_sum L.left).map
        (measurable_samplerLeftMul d A).aemeasurable := by
  change decodedComponentMixture d hd
      (fun omega ↦ L.weight (xor (orthogonalMatrixParity A) omega)) _
      (fun omega ↦ (L.left (xor (orthogonalMatrixParity A) omega)).map
        (measurable_correctedOrthogonalFactor d hd A).aemeasurable) = _
  exact decodedComponentMixture_map_correctedOrthogonalFactor_relabel
    d hd A L.weight L.weight_sum L.left

/-- Right-law specialization of deterministic correction and relabeling. -/
theorem decodedComponentMixture_applyPairRelabel_right
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1))
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd
        ((correctedOrthogonalDeterministicIsometry d hd A).applyPairRelabel
          (orthogonalMatrixParity A) L).weight
        ((correctedOrthogonalDeterministicIsometry d hd A).applyPairRelabel
          (orthogonalMatrixParity A) L).weight_sum
        ((correctedOrthogonalDeterministicIsometry d hd A).applyPairRelabel
          (orthogonalMatrixParity A) L).right =
      (decodedComponentMixture d hd L.weight L.weight_sum L.right).map
        (measurable_samplerLeftMul d A).aemeasurable := by
  change decodedComponentMixture d hd
      (fun omega ↦ L.weight (xor (orthogonalMatrixParity A) omega)) _
      (fun omega ↦ (L.right (xor (orthogonalMatrixParity A) omega)).map
        (measurable_correctedOrthogonalFactor d hd A).aemeasurable) = _
  exact decodedComponentMixture_map_correctedOrthogonalFactor_relabel
    d hd A L.weight L.weight_sum L.right

/-- Update a state/factor pair, whose state is stored first. -/
def samplerSweepUpdateOutput (n : ℕ) (a : OrthogonalMatrix (n + 1)) :
    OrthogonalMatrix (n + 1) × OrthogonalMatrix (n + 1) →
      OrthogonalMatrix (n + 1) := fun p ↦ a * p.2 * p.1

theorem measurable_samplerSweepUpdateOutput (n : ℕ)
    (a : OrthogonalMatrix (n + 1)) :
    Measurable (samplerSweepUpdateOutput n a) :=
  (measurable_const.mul measurable_snd).mul measurable_fst

/-- One sweep-law update followed by the deterministic insertion `a`.
The state-first product ordering is chosen to match `finSnocEquiv`. -/
def samplerSweepUpdate (n : ℕ)
    (a : OrthogonalMatrix (n + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (n + 1))) :
    ProbabilityMeasure (OrthogonalMatrix (n + 1)) :=
  (mu.prod (sweepLaw n)).map
    (measurable_samplerSweepUpdateOutput n a).aemeasurable

/-- The state-first update is exactly random left multiplication followed by
left multiplication by the deterministic insertion. -/
theorem samplerSweepUpdate_eq_map_randomLeftLaw (n : ℕ)
    (a : OrthogonalMatrix (n + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (n + 1))) :
    samplerSweepUpdate n a mu =
      (samplerRandomLeftLaw (sweepLaw n) mu).map
        (measurable_samplerLeftMul n a).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [samplerSweepUpdate, samplerRandomLeftLaw,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (measurable_samplerLeftMul n a) measurable_mul]
  rw [← Measure.prod_swap]
  rw [Measure.map_map
    (measurable_samplerSweepUpdateOutput n a) measurable_swap]
  congr 1
  funext p
  simp [samplerSweepUpdateOutput, samplerLeftMul, Function.comp_def,
    mul_assoc]

/-- Splitting off the last parameter exposes the last update in
`processOutput`, in every dimension. -/
theorem processOutput_snoc (n k : ℕ)
    (A : Fin (k + 2) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1))
    (omega : (Fin k → SweepRandomness n) × SweepRandomness n) :
    processOutput n (k + 1) A x
        ((finSnocEquiv (SweepRandomness n) k).symm omega) =
      A (Fin.last (k + 1)) * sweepFactor n omega.2 *
        processOutput n k (fun i ↦ A i.castSucc) x omega.1 := by
  unfold processOutput
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp [finSnocEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    mul_assoc]
  rfl

/-- The exact one-step recurrence for the sampler law. -/
theorem processLaw_succ_eq_samplerSweepUpdate (n k : ℕ)
    (A : Fin (k + 2) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) :
    processLaw n (k + 1) A x =
      samplerSweepUpdate n (A (Fin.last (k + 1)))
        (processLaw n k (fun i ↦ A i.castSucc) x) := by
  let split : ProcessRandomness n (k + 1) →
      (Fin k → SweepRandomness n) × SweepRandomness n :=
    finSnocEquiv (SweepRandomness n) k
  let priorOutput : (Fin k → SweepRandomness n) → OrthogonalMatrix (n + 1) :=
    processOutput n k (fun i ↦ A i.castSucc) x
  let lastOutput : (Fin k → SweepRandomness n) × SweepRandomness n →
      OrthogonalMatrix (n + 1) := fun omega ↦
    A (Fin.last (k + 1)) * sweepFactor n omega.2 * priorOutput omega.1
  have hsplit : MeasurePreserving split
      (processParameterLaw n (k + 1) : Measure (ProcessRandomness n (k + 1)))
      ((processParameterLaw n k : Measure (ProcessRandomness n k)).prod
        (sweepParameterLaw n : Measure (SweepRandomness n))) := by
    simpa [split, processParameterLaw] using
      measurePreserving_finSnocEquiv
        (sweepParameterLaw n : Measure (SweepRandomness n)) k
  have hlast : Measurable lastOutput := by
    exact (measurable_const.mul
      ((measurable_sweepFactor n).comp measurable_snd)).mul
        ((measurable_processOutput n k (fun i ↦ A i.castSucc) x).comp
          measurable_fst)
  have hfun : processOutput n (k + 1) A x = lastOutput ∘ split := by
    funext omega
    have h := processOutput_snoc n k A x
      (finSnocEquiv (SweepRandomness n) k omega)
    simpa [lastOutput, priorOutput, split] using h
  apply ProbabilityMeasure.toMeasure_injective
  simp only [processLaw, ProbabilityMeasure.toMeasure_map]
  rw [hfun]
  rw [← Measure.map_map hlast hsplit.measurable, hsplit.map_eq]
  simp only [samplerSweepUpdate, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod, sweepLaw]
  rw [Measure.map_prod_map _ _
    (measurable_processOutput n k (fun i ↦ A i.castSucc) x)
    (measurable_sweepFactor n)]
  rw [Measure.map_map
    (measurable_samplerSweepUpdateOutput n (A (Fin.last (k + 1))))
    ((measurable_processOutput n k (fun i ↦ A i.castSucc) x).prodMap
      (measurable_sweepFactor n))]
  rfl

/-- Recursive law generated by the initial deterministic insertion and the
successive sampler sweep updates. -/
def samplerProcessLawRec (n : ℕ) :
    (m : ℕ) → (Fin (m + 1) → OrthogonalMatrix (n + 1)) →
      OrthogonalMatrix (n + 1) → ProbabilityMeasure (OrthogonalMatrix (n + 1))
  | 0, A, x => MeasureTheory.diracProba (A 0 * x)
  | k + 1, A, x =>
      samplerSweepUpdate n (A (Fin.last (k + 1)))
        (samplerProcessLawRec n k (fun i ↦ A i.castSucc) x)

/-- `processLaw` is exactly the recursive independent-sweep evolution. -/
theorem processLaw_eq_samplerProcessLawRec (n m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) :
    processLaw n m A x = samplerProcessLawRec n m A x := by
  induction m with
  | zero =>
      apply ProbabilityMeasure.toMeasure_injective
      simp only [processLaw, processParameterLaw, samplerProcessLawRec,
        ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_pi,
        MeasureTheory.diracProba, ProbabilityMeasure.coe_mk]
      rw [Measure.pi_of_empty,
        Measure.map_dirac' (measurable_processOutput n 0 A x)]
      rfl
  | succ k ih =>
      rw [processLaw_succ_eq_samplerSweepUpdate]
      simp only [samplerProcessLawRec]
      rw [ih]

/-- The same endpoint identity with each update displayed in the conventional
random-left-law form. -/
theorem processLaw_succ_eq_map_randomLeftLaw (n k : ℕ)
    (A : Fin (k + 2) → OrthogonalMatrix (n + 1))
    (x : OrthogonalMatrix (n + 1)) :
    processLaw n (k + 1) A x =
      (samplerRandomLeftLaw (sweepLaw n)
        (processLaw n k (fun i ↦ A i.castSucc) x)).map
          (measurable_samplerLeftMul n (A (Fin.last (k + 1)))).aemeasurable := by
  rw [processLaw_succ_eq_samplerSweepUpdate,
    samplerSweepUpdate_eq_map_randomLeftLaw]

end

end RotationMixing

import RotationMixing.Sampler
import RotationMixing.SphericalHaar
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The exact two-dimensional case

In matrix order two, a single adjacent angle together with the uniformly
chosen permutation already gives normalized Haar measure on the full
orthogonal group.  This file first identifies the angle parametrization with
Haar measure on `SO(2)` and then proves the corresponding statement for the
sampler.
-/

open MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- The two coordinate indices, named to keep the explicit matrix proofs
readable. -/
def finTwoZero : Fin 2 := 0

def finTwoOne : Fin 2 := 1

/-- The standard angle parametrization of `SO(2)`. -/
def angleToSO2 (theta : Real.Angle) :
    Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  angleSpecialOrthogonal finTwoZero finTwoOne (by decide) theta

theorem continuous_angleToSO2 : Continuous angleToSO2 := by
  exact (continuous_angleCoordRot finTwoZero finTwoOne).subtype_mk _

theorem angleToSO2_add (theta phi : Real.Angle) :
    angleToSO2 (theta + phi) = angleToSO2 theta * angleToSO2 phi := by
  apply Subtype.ext
  exact angleCoordRot_add finTwoZero finTwoOne (by decide) theta phi

/-- Every special orthogonal two-by-two matrix is a rotation. -/
theorem angleToSO2_surjective : Function.Surjective angleToSO2 := by
  intro U
  let z : ℂ := ⟨(U : Matrix (Fin 2) (Fin 2) ℝ) 0 0,
    (U : Matrix (Fin 2) (Fin 2) ℝ) 0 1⟩
  have hU := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp U.property
  have hzsq : Complex.normSq z = 1 := by
    simpa [z, Complex.normSq_apply, pow_two] using hU.2.2
  have hznorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, hzsq]
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hznorm
    norm_num at hznorm
  let theta : Real.Angle := (Complex.arg z : ℝ)
  refine ⟨theta, ?_⟩
  apply Subtype.ext
  rw [← Matrix.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [angleToSO2, angleSpecialOrthogonal]
    simp [angleCoordRot, E, finTwoZero, finTwoOne, Matrix.mul_apply]
    rw [Real.Angle.cos_coe, Complex.cos_arg hz0, hznorm]
    simp [z]
  · simp only [angleToSO2, angleSpecialOrthogonal]
    simp [angleCoordRot, E, finTwoZero, finTwoOne, Matrix.mul_apply]
    rw [Real.Angle.sin_coe, Complex.sin_arg, hznorm]
    simp [z]
  · simp only [angleToSO2, angleSpecialOrthogonal]
    simp [angleCoordRot, E, finTwoZero, finTwoOne, Matrix.mul_apply]
    rw [Real.Angle.sin_coe, Complex.sin_arg, hznorm]
    dsimp [z]
    linarith [hU.2.1]
  · simp only [angleToSO2, angleSpecialOrthogonal]
    simp [angleCoordRot, E, finTwoZero, finTwoOne, Matrix.mul_apply]
    rw [Real.Angle.cos_coe, Complex.cos_arg hz0, hznorm]
    simpa [z] using hU.1

/-- The angle law transported to `SO(2)`. -/
def angleSO2Probability :
    ProbabilityMeasure (Matrix.specialOrthogonalGroup (Fin 2) ℝ) :=
  uniformAngle.map continuous_angleToSO2.measurable.aemeasurable

/-- Pushing normalized circle measure through the standard rotation
parametrization gives normalized Haar probability on `SO(2)`. -/
theorem angleSO2Probability_eq_haarProbability :
    angleSO2Probability =
      haarProbability (Matrix.specialOrthogonalGroup (Fin 2) ℝ) := by
  letI : Measure.IsAddLeftInvariant
      (uniformAngle : Measure Real.Angle) := by
    change Measure.IsAddLeftInvariant AddCircle.haarAddCircle
    infer_instance
  letI : Measure.IsMulLeftInvariant
      (angleSO2Probability :
        Measure (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) := by
    constructor
    intro g
    obtain ⟨theta, rfl⟩ := angleToSO2_surjective g
    simp only [angleSO2Probability, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_const_mul (angleToSO2 theta))
      continuous_angleToSO2.measurable]
    have hfun : (fun x ↦ angleToSO2 theta * x) ∘ angleToSO2 =
        fun phi ↦ angleToSO2 (theta + phi) := by
      funext phi
      exact (angleToSO2_add theta phi).symm
    rw [hfun]
    calc
      Measure.map (fun phi ↦ angleToSO2 (theta + phi))
          (uniformAngle : Measure Real.Angle) =
          Measure.map (angleToSO2 ∘ fun phi ↦ theta + phi)
            (uniformAngle : Measure Real.Angle) := by rfl
      _ = Measure.map angleToSO2
          (Measure.map (fun phi ↦ theta + phi)
            (uniformAngle : Measure Real.Angle)) := by
        rw [Measure.map_map continuous_angleToSO2.measurable
          (measurable_const_add theta)]
      _ = Measure.map angleToSO2 (uniformAngle : Measure Real.Angle) := by
        rw [map_add_left_eq_self]
  exact probabilityMeasure_eq_haarProbability_of_isMulLeftInvariant
    (Matrix.specialOrthogonalGroup (Fin 2) ℝ) angleSO2Probability

/-- The same standard rotation, bundled in the full orthogonal group. -/
def angleToO2 (theta : Real.Angle) :
    Matrix.orthogonalGroup (Fin 2) ℝ :=
  angleOrthogonal finTwoZero finTwoOne (by decide) theta

theorem continuous_angleToO2 : Continuous angleToO2 := by
  exact continuous_angleOrthogonal finTwoZero finTwoOne (by decide)

theorem angleToO2_add (theta phi : Real.Angle) :
    angleToO2 (theta + phi) = angleToO2 theta * angleToO2 phi := by
  apply Subtype.ext
  exact angleCoordRot_add finTwoZero finTwoOne (by decide) theta phi

/-- The nontrivial coordinate permutation in dimension two. -/
def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- Reflection across the diagonal, represented by the transposition matrix. -/
def reflectionTwo : Matrix.orthogonalGroup (Fin 2) ℝ :=
  permutationOrthogonal 2 swapTwo

@[simp]
theorem reflectionTwo_det :
    Matrix.det (reflectionTwo : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  simp [reflectionTwo, swapTwo]

@[simp]
theorem reflectionTwo_sq : reflectionTwo * reflectionTwo = 1 := by
  apply Subtype.ext
  rw [← Matrix.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectionTwo, permutationOrthogonal, swapTwo, Matrix.mul_apply]

/-- A reflection changes the sign of the rotation angle when it is moved
through a two-dimensional rotation. -/
theorem reflectionTwo_mul_angleToO2 (theta : Real.Angle) :
    reflectionTwo * angleToO2 theta = angleToO2 (-theta) * reflectionTwo := by
  apply Subtype.ext
  rw [← Matrix.ext_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [reflectionTwo, permutationOrthogonal, swapTwo, angleToO2,
      angleOrthogonal, angleCoordRot, E, finTwoZero, finTwoOne, Matrix.mul_apply]

/-- Multiplication of bundled permutation matrices follows the contravariant
convention of `Matrix.permMatrix`. -/
theorem permutationOrthogonal_mul (sigma tau : Equiv.Perm (Fin 2)) :
    permutationOrthogonal 2 sigma * permutationOrthogonal 2 tau =
      permutationOrthogonal 2 (tau * sigma) := by
  apply Subtype.ext
  exact (Matrix.permMatrix_mul (R := ℝ) tau sigma).symm

/-- One scalar angle and one permutation give the dimension-two sweep
factor. -/
def scalarSweepFactor
    (omega : Real.Angle × Equiv.Perm (Fin 2)) :
      Matrix.orthogonalGroup (Fin 2) ℝ :=
  angleToO2 omega.1 * permutationOrthogonal 2 omega.2

theorem sweepFactor_one (omega : SweepRandomness 1) :
    sweepFactor 1 omega = scalarSweepFactor (omega.1 0, omega.2) := by
  unfold sweepFactor adjacentSweep scalarSweepFactor
  rw [List.finRange_succ, List.finRange_zero]
  simp [adjacentRotation, angleToO2, finTwoZero, finTwoOne]

/-- Scalar form of the dimension-two sweep parameter law. -/
def scalarSweepParameterLaw :
    ProbabilityMeasure (Real.Angle × Equiv.Perm (Fin 2)) :=
  uniformAngle.prod (uniformPermutation 2)

theorem measurable_scalarSweepFactor : Measurable scalarSweepFactor := by
  exact (continuous_angleToO2.measurable.comp measurable_fst).mul
    ((measurable_permutationOrthogonal 2).comp measurable_snd)

/-- The `Fin 1` angle tuple in the sampler is exactly one scalar uniform
angle. -/
theorem sweepLaw_one_eq_scalarSweepFactor_map :
    sweepLaw 1 = scalarSweepParameterLaw.map
      measurable_scalarSweepFactor.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [sweepLaw, ProbabilityMeasure.toMeasure_map,
    scalarSweepParameterLaw, ProbabilityMeasure.toMeasure_prod,
    sweepParameterLaw, ProbabilityMeasure.toMeasure_pi]
  let e : (Fin 1 → Real.Angle) ≃ᵐ Real.Angle :=
    MeasurableEquiv.funUnique (Fin 1) Real.Angle
  have he : MeasurePreserving e
      (Measure.pi (fun _ : Fin 1 ↦ (uniformAngle : Measure Real.Angle)))
      (uniformAngle : Measure Real.Angle) := by
    exact measurePreserving_funUnique (uniformAngle : Measure Real.Angle) (Fin 1)
  have hep := he.prod (MeasurePreserving.id
    (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2))))
  have hfun : sweepFactor 1 = scalarSweepFactor ∘ Prod.map e id := by
    funext omega
    rw [sweepFactor_one]
    rfl
  calc
    Measure.map (sweepFactor 1)
        ((Measure.pi (fun _ : Fin 1 ↦ (uniformAngle : Measure Real.Angle))).prod
          (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2)))) =
      Measure.map scalarSweepFactor
        (Measure.map (Prod.map e id)
          ((Measure.pi (fun _ : Fin 1 ↦ (uniformAngle : Measure Real.Angle))).prod
            (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2))))) := by
        rw [Measure.map_map measurable_scalarSweepFactor hep.measurable, hfun]
    _ = Measure.map scalarSweepFactor
        ((uniformAngle : Measure Real.Angle).prod
          (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2)))) := by
      rw [hep.map_eq]

/-- Normalized angle measure is preserved by a fixed translation. -/
theorem measurePreserving_uniformAngle_add_left (alpha : Real.Angle) :
    MeasurePreserving (fun theta : Real.Angle ↦ alpha + theta)
      (uniformAngle : Measure Real.Angle)
      (uniformAngle : Measure Real.Angle) := by
  refine ⟨measurable_const_add alpha, ?_⟩
  change Measure.map (fun theta : Real.Angle ↦ alpha + theta)
      AddCircle.haarAddCircle = AddCircle.haarAddCircle
  exact map_add_left_eq_self AddCircle.haarAddCircle alpha

/-- Normalized angle measure is also preserved by reflection followed by a
translation. -/
theorem measurePreserving_uniformAngle_sub (alpha : Real.Angle) :
    MeasurePreserving (fun theta : Real.Angle ↦ alpha - theta)
      (uniformAngle : Measure Real.Angle)
      (uniformAngle : Measure Real.Angle) := by
  refine ⟨measurable_const.sub measurable_id, ?_⟩
  letI : Measure.IsAddHaarMeasure
      (uniformAngle : Measure Real.Angle) := by
    change Measure.IsAddHaarMeasure AddCircle.haarAddCircle
    infer_instance
  rw [show (fun theta : Real.Angle ↦ alpha - theta) =
      (fun theta : Real.Angle ↦ alpha + theta) ∘ Neg.neg by
    funext theta
    simp [sub_eq_add_neg]]
  rw [← Measure.map_map (measurable_const_add alpha) measurable_neg]
  rw [Measure.map_neg_eq_self]
  exact map_add_left_eq_self (uniformAngle : Measure Real.Angle) alpha

/-- Uniform counting probability on a finite group is invariant under right
translation. -/
theorem measurePreserving_uniformPermutation_mul_right
    (tau : Equiv.Perm (Fin 2)) :
    MeasurePreserving (fun sigma : Equiv.Perm (Fin 2) ↦ sigma * tau)
      (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2)))
      (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2))) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  change Measure.map (fun sigma : Equiv.Perm (Fin 2) ↦ sigma * tau)
      (ProbabilityTheory.uniformOn Set.univ) =
    ProbabilityTheory.uniformOn Set.univ
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs]
  rw [ProbabilityTheory.uniformOn_univ,
    ProbabilityTheory.uniformOn_univ]
  rw [Measure.count_apply (hs.preimage Measurable.of_discrete),
    Measure.count_apply hs,
    encard_preimage_of_bijective (Group.mulRight_bijective tau)]

/-- An orthogonal two-by-two matrix has determinant `1` or `-1`. -/
theorem orthogonalTwo_det_eq_one_or_neg_one
    (g : Matrix.orthogonalGroup (Fin 2) ℝ) :
    Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 ∨
      Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = -1 := by
  have horth :
      (g : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.transpose (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp g.property
  have hdet := congrArg Matrix.det horth
  have hsq : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using hdet
  exact mul_self_eq_one_iff.mp hsq

/-- The orientation-preserving component of `O(2)` is parametrized by an
angle. -/
theorem angleToO2_surjective_of_det_eq_one
    (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hg : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = 1) :
    ∃ alpha, angleToO2 alpha = g := by
  let U : Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
    ⟨g, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨g.property, hg⟩⟩
  obtain ⟨alpha, halpha⟩ := angleToSO2_surjective U
  refine ⟨alpha, ?_⟩
  apply Subtype.ext
  simpa [angleToSO2, angleToO2, angleSpecialOrthogonal,
    angleOrthogonal] using congrArg Subtype.val halpha

/-- The other component of `O(2)` is the right coset of the standard
reflection. -/
theorem angleToO2_mul_reflectionTwo_surjective_of_det_eq_neg_one
    (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    (hg : Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) = -1) :
    ∃ alpha, angleToO2 alpha * reflectionTwo = g := by
  have hdet : Matrix.det
      (((g * reflectionTwo) : Matrix.orthogonalGroup (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    change Matrix.det
      ((g : Matrix (Fin 2) (Fin 2) ℝ) *
        (reflectionTwo : Matrix (Fin 2) (Fin 2) ℝ)) = 1
    rw [Matrix.det_mul, hg, reflectionTwo_det]
    norm_num
  obtain ⟨alpha, halpha⟩ :=
    angleToO2_surjective_of_det_eq_one (g * reflectionTwo) hdet
  refine ⟨alpha, ?_⟩
  rw [halpha, mul_assoc, reflectionTwo_sq, mul_one]

/-- Parameter change induced by left multiplication by a rotation. -/
def scalarRotationTransform (alpha : Real.Angle)
    (omega : Real.Angle × Equiv.Perm (Fin 2)) :
    Real.Angle × Equiv.Perm (Fin 2) :=
  (alpha + omega.1, omega.2)

/-- Parameter change induced by left multiplication by a reflection coset
representative. -/
def scalarReflectionTransform (alpha : Real.Angle)
    (omega : Real.Angle × Equiv.Perm (Fin 2)) :
    Real.Angle × Equiv.Perm (Fin 2) :=
  (alpha - omega.1, omega.2 * swapTwo)

theorem measurePreserving_scalarRotationTransform (alpha : Real.Angle) :
    MeasurePreserving (scalarRotationTransform alpha)
      (scalarSweepParameterLaw :
        Measure (Real.Angle × Equiv.Perm (Fin 2)))
      (scalarSweepParameterLaw :
        Measure (Real.Angle × Equiv.Perm (Fin 2))) := by
  have hfun : scalarRotationTransform alpha =
      Prod.map (fun theta : Real.Angle ↦ alpha + theta) id := by
    funext omega
    rfl
  rw [hfun]
  exact (measurePreserving_uniformAngle_add_left alpha).prod
    (MeasurePreserving.id
      (uniformPermutation 2 : Measure (Equiv.Perm (Fin 2))))

theorem measurePreserving_scalarReflectionTransform (alpha : Real.Angle) :
    MeasurePreserving (scalarReflectionTransform alpha)
      (scalarSweepParameterLaw :
        Measure (Real.Angle × Equiv.Perm (Fin 2)))
      (scalarSweepParameterLaw :
        Measure (Real.Angle × Equiv.Perm (Fin 2))) := by
  have hfun : scalarReflectionTransform alpha =
      Prod.map (fun theta : Real.Angle ↦ alpha - theta)
        (fun sigma : Equiv.Perm (Fin 2) ↦ sigma * swapTwo) := by
    funext omega
    rfl
  rw [hfun]
  exact (measurePreserving_uniformAngle_sub alpha).prod
    (measurePreserving_uniformPermutation_mul_right swapTwo)

theorem scalarSweepFactor_rotationTransform (alpha : Real.Angle)
    (omega : Real.Angle × Equiv.Perm (Fin 2)) :
    scalarSweepFactor (scalarRotationTransform alpha omega) =
      angleToO2 alpha * scalarSweepFactor omega := by
  simp only [scalarSweepFactor, scalarRotationTransform]
  rw [angleToO2_add]
  simp [mul_assoc]

theorem scalarSweepFactor_reflectionTransform (alpha : Real.Angle)
    (omega : Real.Angle × Equiv.Perm (Fin 2)) :
    scalarSweepFactor (scalarReflectionTransform alpha omega) =
      (angleToO2 alpha * reflectionTwo) * scalarSweepFactor omega := by
  symm
  calc
    (angleToO2 alpha * reflectionTwo) * scalarSweepFactor omega =
        angleToO2 alpha * (reflectionTwo * angleToO2 omega.1) *
          permutationOrthogonal 2 omega.2 := by
      simp [scalarSweepFactor, mul_assoc]
    _ = angleToO2 alpha * (angleToO2 (-omega.1) * reflectionTwo) *
          permutationOrthogonal 2 omega.2 := by
      rw [reflectionTwo_mul_angleToO2]
    _ = (angleToO2 alpha * angleToO2 (-omega.1)) *
          (reflectionTwo * permutationOrthogonal 2 omega.2) := by
      simp [mul_assoc]
    _ = angleToO2 (alpha - omega.1) *
          permutationOrthogonal 2 (omega.2 * swapTwo) := by
      rw [← angleToO2_add, show alpha + -omega.1 = alpha - omega.1 by
        simp [sub_eq_add_neg]]
      rw [reflectionTwo, permutationOrthogonal_mul]
    _ = scalarSweepFactor (scalarReflectionTransform alpha omega) := rfl

/-- The scalar dimension-two sweep factor law is left invariant under every
orthogonal matrix. -/
theorem scalarSweepFactorLaw_isMulLeftInvariant :
    Measure.IsMulLeftInvariant
      ((scalarSweepParameterLaw.map
          measurable_scalarSweepFactor.aemeasurable :
        ProbabilityMeasure (Matrix.orthogonalGroup (Fin 2) ℝ)) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) := by
  constructor
  intro g
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_const_mul g)
    measurable_scalarSweepFactor]
  rcases orthogonalTwo_det_eq_one_or_neg_one g with hg | hg
  · obtain ⟨alpha, halpha⟩ := angleToO2_surjective_of_det_eq_one g hg
    rw [← halpha]
    have hT := measurePreserving_scalarRotationTransform alpha
    have hfun :
        (fun x ↦ angleToO2 alpha * x) ∘ scalarSweepFactor =
          scalarSweepFactor ∘ scalarRotationTransform alpha := by
      funext omega
      exact (scalarSweepFactor_rotationTransform alpha omega).symm
    rw [hfun]
    rw [← Measure.map_map measurable_scalarSweepFactor hT.measurable]
    rw [hT.map_eq]
  · obtain ⟨alpha, halpha⟩ :=
      angleToO2_mul_reflectionTwo_surjective_of_det_eq_neg_one g hg
    rw [← halpha]
    have hT := measurePreserving_scalarReflectionTransform alpha
    have hfun :
        (fun x ↦ (angleToO2 alpha * reflectionTwo) * x) ∘
            scalarSweepFactor =
          scalarSweepFactor ∘ scalarReflectionTransform alpha := by
      funext omega
      exact (scalarSweepFactor_reflectionTransform alpha omega).symm
    rw [hfun]
    rw [← Measure.map_map measurable_scalarSweepFactor hT.measurable]
    rw [hT.map_eq]

/-- In matrix order two, a single sweep is already exactly normalized Haar
probability on the full orthogonal group. -/
theorem sweepLaw_one_eq_haarProbability :
    sweepLaw 1 =
      haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) := by
  calc
    sweepLaw 1 = scalarSweepParameterLaw.map
        measurable_scalarSweepFactor.aemeasurable :=
      sweepLaw_one_eq_scalarSweepFactor_map
    _ = haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) := by
      letI := scalarSweepFactorLaw_isMulLeftInvariant
      exact probabilityMeasure_eq_haarProbability_of_isMulLeftInvariant
        (Matrix.orthogonalGroup (Fin 2) ℝ)
        (scalarSweepParameterLaw.map
          measurable_scalarSweepFactor.aemeasurable)

/-- Splitting off the final randomness coordinate exposes the final sweep as
one left Haar factor, with the whole earlier trajectory appearing only as a
right multiplier. -/
theorem processOutput_one_snoc (k : ℕ)
    (A : Fin (k + 2) → Matrix.orthogonalGroup (Fin 2) ℝ)
    (x : Matrix.orthogonalGroup (Fin 2) ℝ)
    (omega : (Fin k → SweepRandomness 1) × SweepRandomness 1) :
    processOutput 1 (k + 1) A x
        ((finSnocEquiv (SweepRandomness 1) k).symm omega) =
      A (Fin.last (k + 1)) * sweepFactor 1 omega.2 *
        processOutput 1 k (fun i ↦ A i.castSucc) x omega.1 := by
  unfold processOutput
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp [finSnocEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
    mul_assoc]
  rfl

/-- A single dimension-two sweep remains Haar after arbitrary deterministic
left and right multiplication. -/
theorem measurePreserving_sweepFactor_one_mul
    (L R : Matrix.orthogonalGroup (Fin 2) ℝ) :
    MeasurePreserving (fun omega : SweepRandomness 1 ↦
        L * sweepFactor 1 omega * R)
      (sweepParameterLaw 1 : Measure (SweepRandomness 1))
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) := by
  have hsweep : MeasurePreserving (sweepFactor 1)
      (sweepParameterLaw 1 : Measure (SweepRandomness 1))
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) := by
    refine ⟨measurable_sweepFactor 1, ?_⟩
    simpa [sweepLaw] using congrArg ProbabilityMeasure.toMeasure
      sweepLaw_one_eq_haarProbability
  have hright : MeasurePreserving
      (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ ↦ Q * R)
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ))
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) :=
    ⟨measurable_mul_const R,
      haarProbability_map_mul_right
        (Matrix.orthogonalGroup (Fin 2) ℝ) R⟩
  have hleft : MeasurePreserving
      (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ ↦ L * Q)
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ))
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) :=
    measurePreserving_mul_left
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) L
  have hcomp := hleft.comp (hright.comp hsweep)
  have hfun : (fun omega : SweepRandomness 1 ↦
      L * sweepFactor 1 omega * R) =
      (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ ↦ L * Q) ∘
        (fun Q : Matrix.orthogonalGroup (Fin 2) ℝ ↦ Q * R) ∘
          sweepFactor 1 := by
    funext omega
    simp [Function.comp_def, mul_assoc]
  rw [hfun]
  exact hcomp

/-- For any positive number of sweeps, the complete sampler output map sends
its product parameter law to Haar measure in dimension two. -/
theorem measurePreserving_processOutput_one_succ (k : ℕ)
    (A : Fin (k + 2) → Matrix.orthogonalGroup (Fin 2) ℝ)
    (x : Matrix.orthogonalGroup (Fin 2) ℝ) :
    MeasurePreserving (processOutput 1 (k + 1) A x)
      (processParameterLaw 1 (k + 1) :
        Measure (ProcessRandomness 1 (k + 1)))
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) := by
  let nu : Measure (SweepRandomness 1) :=
    (sweepParameterLaw 1 : Measure (SweepRandomness 1))
  let mu : Measure (Fin k → SweepRandomness 1) :=
    Measure.pi (fun _ : Fin k ↦ nu)
  let split : ProcessRandomness 1 (k + 1) →
      (Fin k → SweepRandomness 1) × SweepRandomness 1 :=
    finSnocEquiv (SweepRandomness 1) k
  let priorOutput : (Fin k → SweepRandomness 1) →
      Matrix.orthogonalGroup (Fin 2) ℝ :=
    processOutput 1 k (fun i ↦ A i.castSucc) x
  let lastOutput : (Fin k → SweepRandomness 1) × SweepRandomness 1 →
      Matrix.orthogonalGroup (Fin 2) ℝ := fun omega ↦
    A (Fin.last (k + 1)) * sweepFactor 1 omega.2 * priorOutput omega.1
  have hsplit : MeasurePreserving split
      (processParameterLaw 1 (k + 1) :
        Measure (ProcessRandomness 1 (k + 1))) (mu.prod nu) := by
    simpa [split, mu, nu, processParameterLaw] using
      measurePreserving_finSnocEquiv
        (sweepParameterLaw 1 : Measure (SweepRandomness 1)) k
  have hfinalMeas : Measurable lastOutput := by
    exact (measurable_const.mul
      ((measurable_sweepFactor 1).comp measurable_snd)).mul
        ((measurable_processOutput 1 k (fun i ↦ A i.castSucc) x).comp
          measurable_fst)
  have hskew : MeasurePreserving
      (fun omega : (Fin k → SweepRandomness 1) × SweepRandomness 1 ↦
        (omega.1, lastOutput omega))
      (mu.prod nu)
      (mu.prod
        (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
          Measure (Matrix.orthogonalGroup (Fin 2) ℝ))) := by
    refine (MeasurePreserving.id mu).skew_product
      (g := fun p q ↦ lastOutput (p, q)) ?_ ?_
    · rw [show Function.uncurry (fun p q ↦ lastOutput (p, q)) =
          lastOutput by
        funext omega
        rcases omega with ⟨p, q⟩
        rfl]
      exact hfinalMeas
    exact Filter.Eventually.of_forall fun p ↦
      (measurePreserving_sweepFactor_one_mul
        (A (Fin.last (k + 1))) (priorOutput p)).map_eq
  have hsnd : MeasurePreserving Prod.snd
      (mu.prod
        (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
          Measure (Matrix.orthogonalGroup (Fin 2) ℝ)))
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) :=
    measurePreserving_snd
  have hfinal : MeasurePreserving lastOutput (mu.prod nu)
      (haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) :
        Measure (Matrix.orthogonalGroup (Fin 2) ℝ)) := by
    have h := hsnd.comp hskew
    simpa [Function.comp_def] using h
  have hfun : processOutput 1 (k + 1) A x = lastOutput ∘ split := by
    funext omega
    have h := processOutput_one_snoc k A x
      (finSnocEquiv (SweepRandomness 1) k omega)
    simpa [lastOutput, priorOutput, split] using h
  rw [hfun]
  exact hfinal.comp hsplit

/-- Manuscript-facing exact dimension-two statement: after at least one
sweep, arbitrary deterministic insertions and any deterministic starting
matrix still give Haar probability. -/
theorem processLaw_one_eq_haarProbability (m : ℕ) (hm : 1 ≤ m)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin 2) ℝ)
    (x : Matrix.orthogonalGroup (Fin 2) ℝ) :
    processLaw 1 m A x =
      haarProbability (Matrix.orthogonalGroup (Fin 2) ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  apply ProbabilityMeasure.toMeasure_injective
  simpa [processLaw] using
    (measurePreserving_processOutput_one_succ k A x).map_eq

end

end RotationMixing

import RotationMixing.ComponentHaar
import RotationMixing.ComponentSweepKernel
import RotationMixing.KernelContraction

/-!
# Haar probability as a fair determinant-component mixture

The determinant-one component is used as the common intrinsic state space.
Right multiplication by a fixed reflection decodes its two copies into the
two determinant components of the full orthogonal group.  This file proves
that the fair mixture of the two decoded component Haar laws is exactly Haar
probability on the full orthogonal group.
-/

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators Topology

namespace RotationMixing

noncomputable section

/-- The determinant of a real orthogonal matrix squares to one. -/
theorem orthogonalMatrix_det_mul_self {n : ℕ} (U : OrthogonalMatrix n) :
    U.1.det * U.1.det = 1 := by
  have horth : U.1.transpose * U.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  have hdet := congrArg Matrix.det horth
  simpa [Matrix.det_mul, Matrix.det_transpose] using hdet

/-- Haar probability on the determinant-one component, decoded into the
ambient determinant component selected by `sigma`. -/
def decodedComponentHaar (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (haarProbability (OrthogonalDetComponent (d + 1) 1)).map
    (measurable_componentParityDecodeRealization d hd sigma).aemeasurable

/-- The fair mixture of the two decoded determinant-component Haar laws. -/
def orthogonalHaarFromComponents (d : ℕ) (hd : 1 ≤ d) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  probabilityMixture ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum (decodedComponentHaar d hd)

/-- Correcting an ambient left multiplication on the right and then decoding
in the toggled component gives the original ambient left multiplication. -/
theorem componentParityDecode_sandwich (d : ℕ) (hd : 1 ≤ d)
    (G : OrthogonalMatrix (d + 1)) (a sigma : Bool)
    (hG : G.1.det = componentParitySign a)
    (U : OrthogonalDetComponent (d + 1) 1) :
    componentParityDecodeRealization d hd (xor a sigma)
        (componentSandwich G (componentParityReflection d hd a) (by
          rw [hG, componentParityReflection_det]
          cases a <;> norm_num [componentParitySign]) U) =
      G * componentParityDecodeRealization d hd sigma U := by
  change
    (G * U.1 * componentParityReflection d hd a) *
        componentParityReflection d hd (xor a sigma) =
      G * (U.1 * componentParityReflection d hd sigma)
  cases a <;> cases sigma <;>
    simp [mul_assoc, componentParityReflection_sq]

/-- Left multiplication sends a decoded component-Haar law to the decoded
law in the determinant-toggled component. -/
theorem decodedComponentHaar_map_mul_left (d : ℕ) (hd : 1 ≤ d)
    (G : OrthogonalMatrix (d + 1)) (a sigma : Bool)
    (hG : G.1.det = componentParitySign a) :
    (decodedComponentHaar d hd sigma).map
        (measurable_const_mul G).aemeasurable =
      decodedComponentHaar d hd (xor a sigma) := by
  let J := componentParityReflection d hd a
  have hdet : G.1.det * J.1.det = 1 := by
    rw [hG, componentParityReflection_det]
    cases a <;> norm_num [componentParitySign, J]
  let S : OrthogonalDetComponent (d + 1) 1 →
      OrthogonalDetComponent (d + 1) 1 := componentSandwich G J hdet
  have hS : Measurable S := measurable_componentSandwich G J hdet
  have hfun :
      (fun X : OrthogonalMatrix (d + 1) ↦ G * X) ∘
          componentParityDecodeRealization d hd sigma =
        componentParityDecodeRealization d hd (xor a sigma) ∘ S := by
    funext U
    exact (componentParityDecode_sandwich d hd G a sigma hG U).symm
  have hhaar := congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_sandwich G J hdet)
  simp only [ProbabilityMeasure.toMeasure_map] at hhaar
  apply ProbabilityMeasure.toMeasure_injective
  simp only [decodedComponentHaar, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_const_mul G)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rw [hfun]
  rw [← Measure.map_map
    (measurable_componentParityDecodeRealization d hd (xor a sigma)) hS]
  rw [hhaar]

/-- The fair decoded-component mixture is invariant under every ambient left
translation. -/
theorem orthogonalHaarFromComponents_map_mul_left (d : ℕ) (hd : 1 ≤ d)
    (G : OrthogonalMatrix (d + 1)) :
    (orthogonalHaarFromComponents d hd).map
        (measurable_const_mul G).aemeasurable =
      orthogonalHaarFromComponents d hd := by
  rw [orthogonalHaarFromComponents,
    probabilityMixture_map ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum (decodedComponentHaar d hd)
      (measurable_const_mul G)]
  rcases orthogonalMatrix_det_eq_one_or_neg_one G with hG | hG
  · have hG' : G.1.det = componentParitySign false := by simpa using hG
    congr 1
    funext sigma
    simpa using decodedComponentHaar_map_mul_left d hd G false sigma hG'
  · have hG' : G.1.det = componentParitySign true := by simpa using hG
    apply ProbabilityMeasure.toMeasure_injective
    simp only [probabilityMixture_toMeasure, Fintype.univ_bool,
      Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_singleton]
    rw [decodedComponentHaar_map_mul_left d hd G true false hG',
      decodedComponentHaar_map_mul_left d hd G true true hG']
    simp only [Bool.true_xor, Bool.not_false, Bool.not_true,
      ParityCouplingKernel.fairWeight]
    ac_rfl

/-- The fair mixture of determinant-one Haar and its reflected copy is
normalized Haar probability on the full orthogonal group. -/
theorem orthogonalHaarFromComponents_eq_haar (d : ℕ) (hd : 1 ≤ d) :
    orthogonalHaarFromComponents d hd =
      haarProbability (OrthogonalMatrix (d + 1)) := by
  let mu := orthogonalHaarFromComponents d hd
  letI : Measure.IsMulLeftInvariant
      (mu : Measure (OrthogonalMatrix (d + 1))) :=
    ⟨fun G ↦ by
      have h := congrArg ProbabilityMeasure.toMeasure
        (orthogonalHaarFromComponents_map_mul_left d hd G)
      exact h⟩
  change mu = haarProbability (OrthogonalMatrix (d + 1))
  exact probabilityMeasure_eq_haarProbability_of_isMulLeftInvariant
    (OrthogonalMatrix (d + 1)) mu

end

end RotationMixing

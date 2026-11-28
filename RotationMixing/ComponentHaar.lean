import RotationMixing.IntrinsicComponent
import RotationMixing.Haar

/-!
# Haar probability on the determinant-one intrinsic component

The intrinsic determinant-one component is a compact topological group.  This
file records the torsor invariance needed by the sampler: if two ambient
orthogonal factors have determinant product one, then `U ↦ B U C` preserves
normalized Haar probability on that component.  Neither factor needs to have
determinant one separately.
-/

open Matrix MeasureTheory
open scoped Topology

namespace RotationMixing

noncomputable section

/-- Ambient two-sided multiplication whose total determinant is one. -/
def componentSandwich {n : ℕ} (B C : OrthogonalMatrix n)
    (hdet : B.1.det * C.1.det = 1)
    (U : OrthogonalDetComponent n 1) : OrthogonalDetComponent n 1 :=
  ⟨B * U.1 * C, by
    change ((B.1 * U.1.1) * C.1).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, U.2]
    simpa [mul_assoc] using hdet⟩

@[simp] theorem componentSandwich_val {n : ℕ} (B C : OrthogonalMatrix n)
    (hdet : B.1.det * C.1.det = 1)
    (U : OrthogonalDetComponent n 1) :
    (componentSandwich B C hdet U).1 = B * U.1 * C := rfl

theorem continuous_componentSandwich {n : ℕ} (B C : OrthogonalMatrix n)
    (hdet : B.1.det * C.1.det = 1) :
    Continuous (componentSandwich B C hdet) := by
  apply (orthogonalDetComponent_val_isEmbedding n 1).continuous_iff.mpr
  exact (continuous_const.mul
    (orthogonalDetComponent_val_isEmbedding n 1).continuous).mul continuous_const

theorem measurable_componentSandwich {n : ℕ} (B C : OrthogonalMatrix n)
    (hdet : B.1.det * C.1.det = 1) :
    Measurable (componentSandwich B C hdet) :=
  (continuous_componentSandwich B C hdet).measurable

/-- Conjugating a determinant-one element by an arbitrary orthogonal matrix
again lies in the determinant-one component. -/
def componentConjugate {n : ℕ} (B : OrthogonalMatrix n)
    (U : OrthogonalDetComponent n 1) : OrthogonalDetComponent n 1 :=
  ⟨B⁻¹ * U.1 * B, by
    have hmul : B⁻¹ * B = (1 : OrthogonalMatrix n) := by simp
    have hBinv : (B⁻¹ : OrthogonalMatrix n).1.det * B.1.det = 1 := by
      calc
        (B⁻¹ : OrthogonalMatrix n).1.det * B.1.det =
            ((B⁻¹ : OrthogonalMatrix n).1 * B.1).det := by
              rw [Matrix.det_mul]
        _ = ((B⁻¹ * B : OrthogonalMatrix n).1).det := rfl
        _ = 1 := by rw [hmul]; simp
    change (((B⁻¹ : OrthogonalMatrix n).1 * U.1.1) * B.1).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, U.2]
    simpa [mul_assoc] using hBinv⟩

@[simp] theorem componentConjugate_val {n : ℕ} (B : OrthogonalMatrix n)
    (U : OrthogonalDetComponent n 1) :
    (componentConjugate B U).1 = B⁻¹ * U.1 * B := rfl

theorem continuous_componentConjugate {n : ℕ} (B : OrthogonalMatrix n) :
    Continuous (componentConjugate B) := by
  apply (orthogonalDetComponent_val_isEmbedding n 1).continuous_iff.mpr
  exact (continuous_const.mul
    (orthogonalDetComponent_val_isEmbedding n 1).continuous).mul continuous_const

theorem measurable_componentConjugate {n : ℕ} (B : OrthogonalMatrix n) :
    Measurable (componentConjugate B) :=
  (continuous_componentConjugate B).measurable

/-- The algebraic identity which transports left translations through an
ambient sandwich map. -/
theorem component_mul_sandwich {n : ℕ} (B C : OrthogonalMatrix n)
    (hdet : B.1.det * C.1.det = 1)
    (G U : OrthogonalDetComponent n 1) :
    G * componentSandwich B C hdet U =
      componentSandwich B C hdet (componentConjugate B G * U) := by
  apply Subtype.ext
  simp only [orthogonalDetComponent_mul_val, componentSandwich_val,
    componentConjugate_val]
  simp [mul_assoc]

/-- Every ambient sandwich with total determinant one preserves normalized
Haar probability on the determinant-one component. -/
theorem componentHaar_map_sandwich {n : ℕ} (B C : OrthogonalMatrix n)
    (hdet : B.1.det * C.1.det = 1) :
    (haarProbability (OrthogonalDetComponent n 1)).map
        (measurable_componentSandwich B C hdet).aemeasurable =
      haarProbability (OrthogonalDetComponent n 1) := by
  let mu : ProbabilityMeasure (OrthogonalDetComponent n 1) :=
    (haarProbability (OrthogonalDetComponent n 1)).map
      (measurable_componentSandwich B C hdet).aemeasurable
  have hleft (G : OrthogonalDetComponent n 1) :
      mu.map (measurable_const_mul G).aemeasurable = mu := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [mu, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_const_mul G)
      (measurable_componentSandwich B C hdet)]
    let K : OrthogonalDetComponent n 1 := componentConjugate B G
    have hcomp : (fun U : OrthogonalDetComponent n 1 ↦ G * U) ∘
        componentSandwich B C hdet =
        componentSandwich B C hdet ∘ (fun U ↦ K * U) := by
      funext U
      exact component_mul_sandwich B C hdet G U
    rw [hcomp]
    rw [← Measure.map_map (measurable_componentSandwich B C hdet)
      (measurable_const_mul K)]
    rw [map_mul_left_eq_self]
  letI : Measure.IsMulLeftInvariant (mu : Measure (OrthogonalDetComponent n 1)) :=
    ⟨fun G ↦ by
      have h := congrArg ProbabilityMeasure.toMeasure (hleft G)
      exact h⟩
  change mu = haarProbability (OrthogonalDetComponent n 1)
  exact probabilityMeasure_eq_haarProbability_of_isMulLeftInvariant
    (OrthogonalDetComponent n 1) mu

end

end RotationMixing

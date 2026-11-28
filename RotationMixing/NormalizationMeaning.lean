import RotationMixing.SphericalHaar
import RotationMixing.MatrixGeometry
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Meaning of the normalized Frobenius distance

This module identifies the manuscript's normalized Frobenius distance with
the mean squared discrepancy of columns and with the mean squared action on a
uniform unit vector.
-/

open MeasureTheory
open scoped Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- The Euclidean vector obtained by applying a real square matrix to a
Euclidean vector. -/
def euclideanMatrixAction {n : ℕ} (A : SquareMatrix n)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (A.mulVec v.ofLp)

/-- A matrix column, regarded as a Euclidean vector. -/
def euclideanMatrixColumn {n : ℕ} (A : SquareMatrix n) (j : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ A i j)

theorem continuous_euclideanMatrixAction {n : ℕ} (A : SquareMatrix n) :
    Continuous (euclideanMatrixAction A) := by
  change Continuous
    ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) A)
  exact ContinuousLinearMap.continuous _

@[simp] theorem euclideanMatrixAction_apply {n : ℕ}
    (A : SquareMatrix n) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (euclideanMatrixAction A v).ofLp i = ∑ j, A i j * v.ofLp j := by
  rfl

@[simp] theorem euclideanMatrixColumn_apply {n : ℕ}
    (A : SquareMatrix n) (j i : Fin n) :
    (euclideanMatrixColumn A j).ofLp i = A i j :=
  rfl

@[simp] theorem euclideanMatrixColumn_sub {n : ℕ}
    (A B : SquareMatrix n) (j : Fin n) :
    euclideanMatrixColumn (A - B) j =
      euclideanMatrixColumn A j - euclideanMatrixColumn B j := by
  apply PiLp.ext
  intro i
  simp

theorem norm_sq_euclideanMatrixColumn {n : ℕ}
    (A : SquareMatrix n) (j : Fin n) :
    ‖euclideanMatrixColumn A j‖ ^ 2 = ∑ i, (A i j) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp only [euclideanMatrixColumn_apply, Real.norm_eq_abs, sq_abs]
  · positivity

/-- Squared Frobenius norm is the sum of the squared Euclidean norms of the
columns. -/
theorem sum_norm_sq_euclideanMatrixColumn {n : ℕ} (A : SquareMatrix n) :
    ∑ j, ‖euclideanMatrixColumn A j‖ ^ 2 = frobeniusSq A := by
  simp_rw [norm_sq_euclideanMatrixColumn]
  rw [frobeniusSq_eq_sum, Finset.sum_comm]

@[simp] theorem euclideanMatrixAction_orthogonalColumnOnSphere {n : ℕ}
    (A : SquareMatrix n) (U : OrthogonalMatrix n) (j : Fin n) :
    euclideanMatrixAction A (orthogonalColumnOnSphere j U) =
      euclideanMatrixColumn (A * U.1) j := by
  apply PiLp.ext
  intro i
  simp [Matrix.mul_apply]

/-- Applying a matrix to every column of an orthogonal matrix preserves the
total column energy. -/
theorem sum_norm_sq_action_orthogonalColumns {n : ℕ}
    (A : SquareMatrix n) (U : OrthogonalMatrix n) :
    ∑ j, ‖euclideanMatrixAction A (orthogonalColumnOnSphere j U)‖ ^ 2 =
      frobeniusSq A := by
  simp_rw [euclideanMatrixAction_orthogonalColumnOnSphere]
  rw [sum_norm_sq_euclideanMatrixColumn,
    frobeniusSq_mul_right_orthogonal]

/-- Squared normalized Frobenius distance is the average squared Euclidean
discrepancy of the matrix columns. -/
theorem normalizedDistance_sq_eq_mean_column_discrepancy {n : ℕ}
    (hn : 0 < n) (U V : OrthogonalMatrix n) :
    normalizedDistance U V ^ 2 =
      (1 / (n : ℝ)) *
        ∑ j, ‖euclideanMatrixColumn U.1 j -
          euclideanMatrixColumn V.1 j‖ ^ 2 := by
  simp_rw [← euclideanMatrixColumn_sub]
  rw [sum_norm_sq_euclideanMatrixColumn, normalizedDistance,
    frobeniusDistance, div_pow, frobenius_norm_sq,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
  ring

theorem continuous_sphere_action_energy {n : ℕ} (A : SquareMatrix n) :
    Continuous (fun v : UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
      ‖euclideanMatrixAction A v‖ ^ 2) := by
  exact ((continuous_euclideanMatrixAction A).comp continuous_subtype_val).norm.pow 2

theorem integrable_sphere_action_energy {n : ℕ} (hn : 0 < n)
    (A : SquareMatrix n) :
    Integrable (fun v : UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
      ‖euclideanMatrixAction A v‖ ^ 2)
      (gaussianSphereProbability n hn :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n)))) := by
  exact integrableOn_univ.mp
    ((continuous_sphere_action_energy A).continuousOn.integrableOn_compact
      isCompact_univ)

theorem integrable_orthogonalHaar_column_action_energy {n : ℕ}
    (hn : 0 < n) (A : SquareMatrix n) (j : Fin n) :
    Integrable (fun U : OrthogonalMatrix n ↦
      ‖euclideanMatrixAction A (orthogonalColumnOnSphere j U)‖ ^ 2)
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) := by
  have hsphere := integrable_sphere_action_energy hn A
  have hmeasure := congrArg ProbabilityMeasure.toMeasure
    (orthogonalHaarColumnProbability_eq_gaussianSphereProbability hn j)
  rw [← hmeasure, orthogonalHaarColumnProbability_toMeasure] at hsphere
  change Integrable
    ((fun v : UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
      ‖euclideanMatrixAction A v‖ ^ 2) ∘ orthogonalColumnOnSphere j)
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
  exact hsphere.comp_aemeasurable
    (measurable_orthogonalColumnOnSphere j).aemeasurable

/-- Integrating a matrix energy against the uniform sphere law is the same as
integrating it along any fixed column of a Haar orthogonal matrix. -/
theorem integral_sphere_action_energy_eq_orthogonalHaar_column {n : ℕ}
    (hn : 0 < n) (A : SquareMatrix n) (j : Fin n) :
    (∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
        ‖euclideanMatrixAction A v‖ ^ 2
      ∂(gaussianSphereProbability n hn :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) =
      ∫ U : OrthogonalMatrix n,
        ‖euclideanMatrixAction A (orthogonalColumnOnSphere j U)‖ ^ 2
      ∂(haarProbability (OrthogonalMatrix n) :
        Measure (OrthogonalMatrix n)) := by
  have hmeasure := congrArg ProbabilityMeasure.toMeasure
    (orthogonalHaarColumnProbability_eq_gaussianSphereProbability hn j)
  rw [← hmeasure, orthogonalHaarColumnProbability_toMeasure]
  exact integral_map
    (measurable_orthogonalColumnOnSphere j).aemeasurable
    (continuous_sphere_action_energy A).aestronglyMeasurable

/-- Summing the identical Haar-column integrals shows that `n` times the
uniform-sphere energy is the squared Frobenius norm. -/
theorem nat_mul_integral_sphere_action_energy {n : ℕ}
    (hn : 0 < n) (A : SquareMatrix n) :
    (n : ℝ) *
        (∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
          ‖euclideanMatrixAction A v‖ ^ 2
        ∂(gaussianSphereProbability n hn :
          Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) =
      frobeniusSq A := by
  let μ : Measure (OrthogonalMatrix n) := haarProbability (OrthogonalMatrix n)
  calc
    (n : ℝ) *
          (∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
            ‖euclideanMatrixAction A v‖ ^ 2
          ∂(gaussianSphereProbability n hn :
            Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) =
        ∑ _j : Fin n,
          ∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
            ‖euclideanMatrixAction A v‖ ^ 2
          ∂(gaussianSphereProbability n hn :
            Measure (UnitSphere (EuclideanSpace ℝ (Fin n)))) := by
      simp
    _ = ∑ j : Fin n,
          ∫ U : OrthogonalMatrix n,
            ‖euclideanMatrixAction A (orthogonalColumnOnSphere j U)‖ ^ 2
          ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      exact integral_sphere_action_energy_eq_orthogonalHaar_column hn A j
    _ = ∫ U : OrthogonalMatrix n,
          ∑ j : Fin n,
            ‖euclideanMatrixAction A (orthogonalColumnOnSphere j U)‖ ^ 2
        ∂μ := by
      rw [integral_finsetSum]
      intro j _
      exact integrable_orthogonalHaar_column_action_energy hn A j
    _ = ∫ _U : OrthogonalMatrix n, frobeniusSq A ∂μ := by
      apply integral_congr_ae
      filter_upwards with U
      exact sum_norm_sq_action_orthogonalColumns A U
    _ = frobeniusSq A := by
      rw [integral_const]
      have hμ : μ Set.univ = 1 := by
        change (haarProbability (OrthogonalMatrix n) :
          Measure (OrthogonalMatrix n)) Set.univ = 1
        exact measure_univ
      rw [Measure.real_def, hμ]
      norm_num

/-- The uniform-sphere second moment of a matrix action is exactly its
squared Frobenius norm divided by the dimension. -/
theorem integral_sphere_action_energy_eq_frobeniusSq_div {n : ℕ}
    (hn : 0 < n) (A : SquareMatrix n) :
    (∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
        ‖euclideanMatrixAction A v‖ ^ 2
      ∂(gaussianSphereProbability n hn :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) =
      (1 / (n : ℝ)) * frobeniusSq A := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have h := nat_mul_integral_sphere_action_energy hn A
  calc
    (∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
        ‖euclideanMatrixAction A v‖ ^ 2
      ∂(gaussianSphereProbability n hn :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) =
        (1 / (n : ℝ)) *
          ((n : ℝ) *
            ∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
              ‖euclideanMatrixAction A v‖ ^ 2
            ∂(gaussianSphereProbability n hn :
              Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) := by
      field_simp
    _ = (1 / (n : ℝ)) * frobeniusSq A := by rw [h]

/-- Squared normalized Frobenius distance is the expected squared discrepancy
on a uniformly distributed unit vector. -/
theorem normalizedDistance_sq_eq_sphere_average {n : ℕ}
    (hn : 0 < n) (U V : OrthogonalMatrix n) :
    normalizedDistance U V ^ 2 =
      ∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
        ‖euclideanMatrixAction (U.1 - V.1) v‖ ^ 2
      ∂(gaussianSphereProbability n hn :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n)))) := by
  calc
    normalizedDistance U V ^ 2 =
        (1 / (n : ℝ)) *
          ∑ j, ‖euclideanMatrixColumn U.1 j -
            euclideanMatrixColumn V.1 j‖ ^ 2 :=
      normalizedDistance_sq_eq_mean_column_discrepancy hn U V
    _ = (1 / (n : ℝ)) * frobeniusSq (U.1 - V.1) := by
      simp_rw [← euclideanMatrixColumn_sub]
      rw [sum_norm_sq_euclideanMatrixColumn]
    _ = ∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
          ‖euclideanMatrixAction (U.1 - V.1) v‖ ^ 2
        ∂(gaussianSphereProbability n hn :
          Measure (UnitSphere (EuclideanSpace ℝ (Fin n)))) :=
      (integral_sphere_action_energy_eq_frobeniusSq_div
        hn (U.1 - V.1)).symm

/-- **Normalization meaning (manuscript equation).**  The normalized squared
distance is both the average squared Euclidean column discrepancy and the
uniform-sphere expected squared action discrepancy. -/
theorem normalizedDistance_sq_normalizationMeaning {n : ℕ}
    (hn : 0 < n) (U V : OrthogonalMatrix n) :
    (normalizedDistance U V ^ 2 =
      (1 / (n : ℝ)) *
        ∑ j, ‖euclideanMatrixColumn U.1 j -
          euclideanMatrixColumn V.1 j‖ ^ 2) ∧
    ((1 / (n : ℝ)) *
        ∑ j, ‖euclideanMatrixColumn U.1 j -
          euclideanMatrixColumn V.1 j‖ ^ 2 =
      ∫ v : UnitSphere (EuclideanSpace ℝ (Fin n)),
        ‖euclideanMatrixAction (U.1 - V.1) v‖ ^ 2
      ∂(gaussianSphereProbability n hn :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n))))) := by
  refine ⟨normalizedDistance_sq_eq_mean_column_discrepancy hn U V, ?_⟩
  exact (normalizedDistance_sq_eq_mean_column_discrepancy hn U V).symm.trans
    (normalizedDistance_sq_eq_sphere_average hn U V)

end

end RotationMixing

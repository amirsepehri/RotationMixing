import RotationMixing.HaarMoments

/-!
# Wasserstein distances in the manuscript's two Frobenius units

Mathlib's induced metric on `OrthogonalMatrix n` is the Frobenius norm metric.  The manuscript's
normalized metric divides every distance by `sqrt n`; Wasserstein distance scales by the same
constant.  We therefore expose both notations explicitly, with the scaling identity by
definition.
-/

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- Wasserstein distance for the unnormalized Frobenius metric. -/
def frobeniusWasserstein (p n : ℕ)
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) : ℝ≥0∞ :=
  wasserstein p μ ν

/-- Wasserstein distance for `ρ(U,V)=‖U-V‖_F/sqrt(n)`. -/
def normalizedWasserstein (p n : ℕ)
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) : ℝ≥0∞ :=
  frobeniusWasserstein p n μ ν / ENNReal.ofReal (Real.sqrt n)

/-- Equation `(Wscaling)` of the manuscript. -/
theorem frobeniusWasserstein_eq_sqrt_mul_normalized {p n : ℕ} (hn : 0 < n)
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) :
    frobeniusWasserstein p n μ ν =
      ENNReal.ofReal (Real.sqrt n) * normalizedWasserstein p n μ ν := by
  rw [normalizedWasserstein]
  exact (ENNReal.mul_div_cancel (by positivity :
    ENNReal.ofReal (Real.sqrt n) ≠ 0) (by simp)).symm

/-- The universal independent-coupling cap, in a form that is definitionally the manuscript's
`sqrt 2` after cancelling `sqrt n`. -/
theorem normalizedWasserstein_two_orthogonalHaar_le_independent_raw {n : ℕ}
    (μ : ProbabilityMeasure (OrthogonalMatrix n)) :
    normalizedWasserstein 2 n μ (haarProbability (OrthogonalMatrix n)) ≤
      (ENNReal.ofReal (2 * (n : ℝ))) ^ ((2 : ℝ)⁻¹) /
        ENNReal.ofReal (Real.sqrt n) := by
  exact ENNReal.div_le_div_right (wasserstein_two_orthogonalHaar_le_independent μ) _

/-- The independent-coupling expression is exactly `sqrt 2` in normalized units. -/
theorem independent_normalized_cost_eq_sqrt_two {n : ℕ} (hn : 0 < n) :
    (ENNReal.ofReal (2 * (n : ℝ))) ^ ((2 : ℝ)⁻¹) /
        ENNReal.ofReal (Real.sqrt n) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [show (2 : ℝ)⁻¹ = 1 / (2 : ℝ) by ring]
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * n) (by norm_num)]
  rw [← Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_div_of_pos (by positivity : 0 < Real.sqrt (n : ℝ))]
  congr 1
  have hsqrtn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hsqrtn]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- Equation `(independentbound)`: every probability law on `O(n)` lies within `sqrt 2` of
Haar in normalized quadratic Wasserstein distance. -/
theorem normalizedWasserstein_two_orthogonalHaar_le_sqrt_two {n : ℕ} (hn : 0 < n)
    (μ : ProbabilityMeasure (OrthogonalMatrix n)) :
    normalizedWasserstein 2 n μ (haarProbability (OrthogonalMatrix n)) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [← independent_normalized_cost_eq_sqrt_two hn]
  exact normalizedWasserstein_two_orthogonalHaar_le_independent_raw μ

end

end RotationMixing

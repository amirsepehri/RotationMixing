import Mathlib

/-!
# Frobenius geometry of real orthogonal matrices

Mathlib offers several inequivalent matrix norms.  This module deliberately opens the
Frobenius-norm scope and gives the paper's normalized and unnormalized distances explicit names.
-/

open scoped Matrix.Norms.Frobenius

namespace RotationMixing

/-- Real square matrices in dimension `n`. -/
abbrev SquareMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- The real orthogonal group in dimension `n`. -/
abbrev OrthogonalMatrix (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

/-- Squared Frobenius norm, expressed as a trace. -/
def frobeniusSq {n : ℕ} (A : SquareMatrix n) : ℝ :=
  Matrix.trace (A.transpose * A)

theorem frobeniusSq_eq_sum {n : ℕ} (A : SquareMatrix n) :
    frobeniusSq A = ∑ i, ∑ j, (A i j) ^ 2 := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  simp only [pow_two]

theorem frobeniusSq_nonneg {n : ℕ} (A : SquareMatrix n) : 0 ≤ frobeniusSq A := by
  rw [frobeniusSq_eq_sum]
  positivity

theorem frobenius_norm_sq {n : ℕ} (A : SquareMatrix n) : ‖A‖ ^ 2 = frobeniusSq A := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · rw [frobeniusSq_eq_sum]
    congr 1
    funext i
    congr 1
    funext j
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  · positivity

theorem frobeniusSq_transpose {n : ℕ} (A : SquareMatrix n) :
    frobeniusSq A.transpose = frobeniusSq A := by
  rw [← frobenius_norm_sq, ← frobenius_norm_sq, Matrix.frobenius_norm_transpose]

theorem frobeniusSq_mul_left_orthogonal {n : ℕ} (U : OrthogonalMatrix n)
    (A : SquareMatrix n) : frobeniusSq (U.1 * A) = frobeniusSq A := by
  rw [frobeniusSq]
  simp only [Matrix.transpose_mul]
  rw [Matrix.mul_assoc A.transpose U.1.transpose (U.1 * A),
    ← Matrix.mul_assoc U.1.transpose U.1 A,
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2]
  simp [frobeniusSq]

theorem frobeniusSq_mul_right_orthogonal {n : ℕ} (A : SquareMatrix n)
    (U : OrthogonalMatrix n) : frobeniusSq (A * U.1) = frobeniusSq A := by
  calc
    frobeniusSq (A * U.1) = frobeniusSq (A * U.1).transpose :=
      (frobeniusSq_transpose _).symm
    _ = frobeniusSq (U.1.transpose * A.transpose) := by rw [Matrix.transpose_mul]
    _ = frobeniusSq A.transpose := by
      exact frobeniusSq_mul_left_orthogonal (Matrix.UnitaryGroup.transpose U) A.transpose
    _ = frobeniusSq A := frobeniusSq_transpose A

theorem frobenius_norm_mul_left_orthogonal {n : ℕ} (U : OrthogonalMatrix n)
    (A : SquareMatrix n) : ‖U.1 * A‖ = ‖A‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq, frobenius_norm_sq, frobeniusSq_mul_left_orthogonal])

theorem frobenius_norm_mul_right_orthogonal {n : ℕ} (A : SquareMatrix n)
    (U : OrthogonalMatrix n) : ‖A * U.1‖ = ‖A‖ := by
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [frobenius_norm_sq, frobenius_norm_sq, frobeniusSq_mul_right_orthogonal])

/-- Unnormalized Frobenius distance on `O(n)`. -/
noncomputable def frobeniusDistance {n : ℕ} (U V : OrthogonalMatrix n) : ℝ :=
  ‖U.1 - V.1‖

/-- Normalized Frobenius distance `ρ(U,V) = ‖U-V‖_F / sqrt(n)`. -/
noncomputable def normalizedDistance {n : ℕ} (U V : OrthogonalMatrix n) : ℝ :=
  frobeniusDistance U V / Real.sqrt n

theorem frobeniusDistance_nonneg {n : ℕ} (U V : OrthogonalMatrix n) :
    0 ≤ frobeniusDistance U V := norm_nonneg _

@[simp] theorem frobeniusDistance_self {n : ℕ} (U : OrthogonalMatrix n) :
    frobeniusDistance U U = 0 := by simp [frobeniusDistance]

theorem frobeniusDistance_comm {n : ℕ} (U V : OrthogonalMatrix n) :
    frobeniusDistance U V = frobeniusDistance V U := by
  simpa [frobeniusDistance] using norm_sub_rev U.1 V.1

theorem frobeniusDistance_triangle {n : ℕ} (U V W : OrthogonalMatrix n) :
    frobeniusDistance U W ≤ frobeniusDistance U V + frobeniusDistance V W := by
  rw [frobeniusDistance, frobeniusDistance, frobeniusDistance]
  calc
    ‖U.1 - W.1‖ = ‖(U.1 - V.1) + (V.1 - W.1)‖ := by
      congr 1
      abel
    _ ≤ ‖U.1 - V.1‖ + ‖V.1 - W.1‖ := norm_add_le _ _

theorem frobeniusDistance_eq_zero_iff {n : ℕ} {U V : OrthogonalMatrix n} :
    frobeniusDistance U V = 0 ↔ U = V := by
  rw [frobeniusDistance, norm_eq_zero, sub_eq_zero]
  exact Subtype.coe_injective.eq_iff

theorem normalizedDistance_nonneg {n : ℕ} (U V : OrthogonalMatrix n) :
    0 ≤ normalizedDistance U V :=
  div_nonneg (frobeniusDistance_nonneg U V) (Real.sqrt_nonneg _)

@[simp] theorem normalizedDistance_self {n : ℕ} (U : OrthogonalMatrix n) :
    normalizedDistance U U = 0 := by simp [normalizedDistance]

theorem normalizedDistance_comm {n : ℕ} (U V : OrthogonalMatrix n) :
    normalizedDistance U V = normalizedDistance V U := by
  rw [normalizedDistance, normalizedDistance, frobeniusDistance_comm]

theorem normalizedDistance_triangle {n : ℕ} (U V W : OrthogonalMatrix n) :
    normalizedDistance U W ≤ normalizedDistance U V + normalizedDistance V W := by
  simp only [normalizedDistance, ← add_div]
  exact div_le_div_of_nonneg_right (frobeniusDistance_triangle U V W) (Real.sqrt_nonneg _)

theorem normalizedDistance_eq_zero_iff {n : ℕ} (hn : 0 < n) {U V : OrthogonalMatrix n} :
    normalizedDistance U V = 0 ↔ U = V := by
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  simp only [normalizedDistance, div_eq_zero_iff, hsqrt, or_false,
    frobeniusDistance_eq_zero_iff]

theorem frobeniusDistance_mul_left {n : ℕ} (A U V : OrthogonalMatrix n) :
    frobeniusDistance (A * U) (A * V) = frobeniusDistance U V := by
  rw [frobeniusDistance, frobeniusDistance]
  change ‖A.1 * U.1 - A.1 * V.1‖ = ‖U.1 - V.1‖
  rw [← Matrix.mul_sub, frobenius_norm_mul_left_orthogonal]

theorem frobeniusDistance_mul_right {n : ℕ} (U V A : OrthogonalMatrix n) :
    frobeniusDistance (U * A) (V * A) = frobeniusDistance U V := by
  rw [frobeniusDistance, frobeniusDistance]
  change ‖U.1 * A.1 - V.1 * A.1‖ = ‖U.1 - V.1‖
  rw [← Matrix.sub_mul, frobenius_norm_mul_right_orthogonal]

theorem normalizedDistance_mul_left {n : ℕ} (A U V : OrthogonalMatrix n) :
    normalizedDistance (A * U) (A * V) = normalizedDistance U V := by
  rw [normalizedDistance, normalizedDistance, frobeniusDistance_mul_left]

theorem normalizedDistance_mul_right {n : ℕ} (U V A : OrthogonalMatrix n) :
    normalizedDistance (U * A) (V * A) = normalizedDistance U V := by
  rw [normalizedDistance, normalizedDistance, frobeniusDistance_mul_right]

theorem frobeniusSq_orthogonal {n : ℕ} (U : OrthogonalMatrix n) :
    frobeniusSq U.1 = n := by
  rw [frobeniusSq, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2,
    Matrix.trace_one]
  simp

theorem frobenius_norm_orthogonal {n : ℕ} (U : OrthogonalMatrix n) : ‖U.1‖ = Real.sqrt n := by
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by
    rw [frobenius_norm_sq, frobeniusSq_orthogonal, Real.sq_sqrt]
    positivity)

theorem frobeniusDistance_le_two_sqrt {n : ℕ} (U V : OrthogonalMatrix n) :
    frobeniusDistance U V ≤ 2 * Real.sqrt n := by
  calc
    frobeniusDistance U V ≤ ‖U.1‖ + ‖V.1‖ := norm_sub_le _ _
    _ = 2 * Real.sqrt n := by rw [frobenius_norm_orthogonal, frobenius_norm_orthogonal]; ring

theorem normalizedDistance_le_two {n : ℕ} (hn : 0 < n) (U V : OrthogonalMatrix n) :
    normalizedDistance U V ≤ 2 := by
  rw [normalizedDistance]
  apply (div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hn))).2
  simpa [mul_comm] using frobeniusDistance_le_two_sqrt U V

/-! ## Exact ambient diameters -/

/-- The antipodal pair `I,-I` attains the ambient Frobenius upper bound. -/
@[simp]
theorem frobeniusDistance_one_neg_one (n : ℕ) :
    frobeniusDistance (1 : OrthogonalMatrix n) (-1 : OrthogonalMatrix n) =
      2 * Real.sqrt n := by
  apply (sq_eq_sq₀ (frobeniusDistance_nonneg _ _) (by positivity)).mp
  rw [frobeniusDistance, frobenius_norm_sq, frobeniusSq_eq_sum]
  change (∑ i : Fin n, ∑ j : Fin n,
    ((1 : SquareMatrix n) i j - (-1 : SquareMatrix n) i j) ^ 2) = _
  simp only [Matrix.one_apply, Matrix.neg_apply, sub_neg_eq_add]
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [← two_mul, mul_pow]
  simp [mul_comm]

/-- The metric diameter of `O(n)` in the ambient Frobenius metric is exactly
`2 * sqrt n`. -/
theorem diam_orthogonalMatrix_eq_two_sqrt (n : ℕ) :
    Metric.diam (Set.univ : Set (OrthogonalMatrix n)) =
      2 * Real.sqrt n := by
  have hb : Bornology.IsBounded (Set.univ : Set (OrthogonalMatrix n)) :=
    Metric.isBounded_iff.2 ⟨2 * Real.sqrt n, by
      intro U _ V _
      simpa [frobeniusDistance, Subtype.dist_eq, dist_eq_norm] using
        frobeniusDistance_le_two_sqrt U V⟩
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro U _ V _
    simpa [frobeniusDistance, Subtype.dist_eq, dist_eq_norm] using
      frobeniusDistance_le_two_sqrt U V
  · have h := Metric.diam_mono
      (show ({(1 : OrthogonalMatrix n), (-1 : OrthogonalMatrix n)} :
        Set (OrthogonalMatrix n)) ⊆ Set.univ by simp) hb
    rw [Metric.diam_pair] at h
    simpa [← frobeniusDistance_one_neg_one n, frobeniusDistance,
      Subtype.dist_eq, dist_eq_norm] using h

/-- The same antipodal pair has normalized distance exactly two. -/
@[simp]
theorem normalizedDistance_one_neg_one {n : ℕ} (hn : 0 < n) :
    normalizedDistance (1 : OrthogonalMatrix n) (-1 : OrthogonalMatrix n) = 2 := by
  rw [normalizedDistance, frobeniusDistance_one_neg_one]
  have hs : Real.sqrt (n : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.2 (by exact_mod_cast hn)
  field_simp

/-- The normalized Frobenius diameter is attained, so the uniform upper
bound `normalizedDistance_le_two` is sharp. -/
theorem exists_normalizedDistance_eq_two {n : ℕ} (hn : 0 < n) :
    ∃ U V : OrthogonalMatrix n, normalizedDistance U V = 2 :=
  ⟨1, -1, normalizedDistance_one_neg_one hn⟩

end RotationMixing

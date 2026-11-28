import Mathlib

/-!
# Explicit constants in the support-entropy lower bounds

The manuscript repeatedly uses the exponent
`floor(n/2) * (2*n - floor(n/2) - 1) / 4`.  Recording its exact even/odd
forms avoids hiding the floor error in asymptotic notation.
-/

namespace RotationMixing

/-- The exponent in the Haar small-ball estimate, interpreted in `ℝ`. -/
noncomputable def halfDimensionExponent (n : ℕ) : ℝ :=
  let k := n / 2
  (k : ℝ) * (2 * (n : ℝ) - k - 1) / 4

theorem halfDimensionExponent_even (q : ℕ) :
    halfDimensionExponent (2 * q) = 3 * (2 * (q : ℝ)) ^ 2 / 16 - (2 * q : ℝ) / 8 := by
  have hdiv : 2 * q / 2 = q := by omega
  simp [halfDimensionExponent, hdiv]
  ring

theorem halfDimensionExponent_odd (q : ℕ) :
    halfDimensionExponent (2 * q + 1) =
      3 * (2 * (q : ℝ) + 1) ^ 2 / 16 - (2 * q + 1 : ℝ) / 4 + 1 / 16 := by
  have hdiv : (2 * q + 1) / 2 = q := by omega
  simp [halfDimensionExponent, hdiv]
  ring

theorem halfDimensionExponent_nonneg (n : ℕ) : 0 ≤ halfDimensionExponent n := by
  cases n with
  | zero => norm_num [halfDimensionExponent]
  | succ n =>
      simp only [halfDimensionExponent]
      apply div_nonneg
      · apply mul_nonneg (by positivity)
        have hnat : (n + 1) / 2 + 1 ≤ 2 * (n + 1) := by omega
        have hreal : (((n + 1) / 2 : ℕ) : ℝ) + 1 ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        nlinarith
      · norm_num

/-- A uniform lower estimate retaining the leading `3 n² / 16` term. -/
theorem halfDimensionExponent_lower (n : ℕ) :
    3 * (n : ℝ) ^ 2 / 16 - (n : ℝ) / 4 ≤ halfDimensionExponent n := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' n
  · subst n
    rw [halfDimensionExponent_even]
    push_cast
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith
  · subst n
    rw [halfDimensionExponent_odd]
    push_cast
    norm_num

/-- The exponent never exceeds its quadratic leading term. -/
theorem halfDimensionExponent_upper (n : ℕ) :
    halfDimensionExponent n ≤ 3 * (n : ℝ) ^ 2 / 16 := by
  obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' n
  · subst n
    rw [halfDimensionExponent_even]
    push_cast
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith
  · subst n
    rw [halfDimensionExponent_odd]
    push_cast
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith

/-- The support-cover cardinality used at normalized radius `1/4`. -/
def supportCoverCard (n m : ℕ) : ℕ :=
  n.factorial ^ m * (40 * m) ^ (m * (n - 1))

theorem supportCoverCard_pos {n m : ℕ} (hm : 1 ≤ m) : 0 < supportCoverCard n m := by
  unfold supportCoverCard
  positivity

/-- The finite-dimensional Haar-ball constant in Theorem 2.2. -/
noncomputable def haarBallConstant (n : ℕ) : ℝ :=
  min 1 (2 ^ (n - n / 2 : ℕ) * (7 / 16 : ℝ) ^ halfDimensionExponent n)

theorem haarBallConstant_nonneg (n : ℕ) : 0 ≤ haarBallConstant n := by
  unfold haarBallConstant
  apply le_min
  · norm_num
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg (by norm_num) _)

theorem haarBallConstant_le_one (n : ℕ) : haarBallConstant n ≤ 1 := by
  exact min_le_left _ _

/-- The truncated union-bound mass `η_{n,m}`. -/
noncomputable def separationError (n m : ℕ) : ℝ :=
  min 1 (supportCoverCard n m * haarBallConstant n)

theorem separationError_mem_unitInterval (n m : ℕ) : separationError n m ∈ Set.Icc 0 1 := by
  constructor
  · unfold separationError
    apply le_min
    · norm_num
    · exact mul_nonneg (by positivity) (haarBallConstant_nonneg n)
  · exact min_le_left _ _

end RotationMixing

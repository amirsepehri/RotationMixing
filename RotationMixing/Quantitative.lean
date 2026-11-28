import Mathlib

/-!
# Quantitative constants from the rotation mixing paper

This file isolates the dimension-dependent constants and the elementary inequalities used
when the geometric contraction estimate is converted into the displayed exponential bounds.
-/

namespace RotationMixing

/-- The one-sweep contraction rate `r_n = sqrt (1 - 2 / n)`. -/
noncomputable def contractionRate (n : ℕ) : ℝ :=
  Real.sqrt (1 - 2 / (n : ℝ))

/-- The normalized component-diameter constant
`b_n = π * sqrt (2 * floor(n / 2) / n)`. -/
noncomputable def diameterConstant (n : ℕ) : ℝ :=
  Real.pi * Real.sqrt (2 * (n / 2 : ℕ) / (n : ℝ))

theorem two_div_lt_one {n : ℕ} (hn : 3 ≤ n) : (2 : ℝ) / n < 1 := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  exact (div_lt_one (by positivity : (0 : ℝ) < n)).2 hn'

theorem contractionRate_nonneg (n : ℕ) : 0 ≤ contractionRate n := by
  exact Real.sqrt_nonneg _

theorem contractionRate_sq {n : ℕ} (hn : 3 ≤ n) :
    contractionRate n ^ 2 = 1 - 2 / (n : ℝ) := by
  rw [contractionRate, Real.sq_sqrt]
  exact (two_div_lt_one hn).le |> sub_nonneg.mpr

theorem contractionRate_lt_one {n : ℕ} (hn : 3 ≤ n) : contractionRate n < 1 := by
  have hs := contractionRate_sq hn
  have hr := contractionRate_nonneg n
  have hdiv : (0 : ℝ) < 2 / n := by positivity
  nlinarith

theorem contractionRate_le_exp {n : ℕ} (_hn : 3 ≤ n) :
    contractionRate n ≤ Real.exp (-(1 : ℝ) / n) := by
  rw [contractionRate, Real.sqrt_le_iff]
  constructor
  · positivity
  · calc
      1 - 2 / (n : ℝ) = 1 + (-(2 : ℝ) / n) := by ring
      _ ≤ Real.exp (-(2 : ℝ) / n) := by simpa [add_comm] using Real.add_one_le_exp (-(2 : ℝ) / n)
      _ = Real.exp (-(1 : ℝ) / n) ^ 2 := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring

theorem contractionRate_pow_le_exp {n m : ℕ} (hn : 3 ≤ n) :
    contractionRate n ^ m ≤ Real.exp (-(m : ℝ) / n) := by
  calc
    contractionRate n ^ m ≤ Real.exp (-(1 : ℝ) / n) ^ m :=
      pow_le_pow_left₀ (contractionRate_nonneg n) (contractionRate_le_exp hn) m
    _ = Real.exp ((m : ℝ) * (-(1 : ℝ) / n)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(m : ℝ) / n) := by
      congr 1
      ring

theorem two_mul_half_le (n : ℕ) : 2 * (n / 2) ≤ n := by omega

theorem diameterRatio_nonneg (n : ℕ) :
    0 ≤ (2 : ℝ) * (n / 2 : ℕ) / n := by positivity

theorem diameterRatio_le_one {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * (n / 2 : ℕ) / n ≤ 1 := by
  apply (div_le_one (by positivity : (0 : ℝ) < n)).2
  exact_mod_cast two_mul_half_le n

theorem diameterConstant_nonneg (n : ℕ) : 0 ≤ diameterConstant n := by
  exact mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _)

theorem diameterConstant_le_pi {n : ℕ} (hn : 1 ≤ n) :
    diameterConstant n ≤ Real.pi := by
  rw [diameterConstant]
  have hsqrt : Real.sqrt ((2 : ℝ) * (n / 2 : ℕ) / n) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact diameterRatio_le_one hn
  nlinarith [Real.pi_pos]

/-- The paper's second displayed upper estimate, reduced to the two elementary bounds above. -/
theorem diameter_mul_contraction_pow_le {n m : ℕ} (hn : 3 ≤ n) :
    diameterConstant n * contractionRate n ^ m ≤
      Real.pi * Real.exp (-(m : ℝ) / n) := by
  calc
    diameterConstant n * contractionRate n ^ m ≤ Real.pi * contractionRate n ^ m :=
      mul_le_mul_of_nonneg_right (diameterConstant_le_pi (by omega))
        (pow_nonneg (contractionRate_nonneg n) _)
    _ ≤ Real.pi * Real.exp (-(m : ℝ) / n) :=
      mul_le_mul_of_nonneg_left (contractionRate_pow_le_exp hn) Real.pi_pos.le

/-- Rescaling the normalized diameter constant by `sqrt n` gives the unnormalized constant. -/
theorem sqrt_mul_diameterConstant {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt n * diameterConstant n = Real.pi * Real.sqrt (2 * (n / 2 : ℕ)) := by
  rw [diameterConstant]
  have hn0 : (0 : ℝ) < n := by positivity
  calc
    Real.sqrt n * (Real.pi * Real.sqrt ((2 : ℝ) * (n / 2 : ℕ) / n)) =
        Real.pi * (Real.sqrt n * Real.sqrt ((2 : ℝ) * (n / 2 : ℕ) / n)) := by ring
    _ = Real.pi * Real.sqrt ((n : ℝ) * ((2 : ℝ) * (n / 2 : ℕ) / n)) := by
      rw [Real.sqrt_mul (show 0 ≤ (n : ℝ) by positivity)]
    _ = Real.pi * Real.sqrt (2 * (n / 2 : ℕ)) := by
      congr 2
      field_simp

end RotationMixing

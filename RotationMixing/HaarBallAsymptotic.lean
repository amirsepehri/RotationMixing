import RotationMixing.StrongLower

open Filter Set
open scoped ENNReal Topology

namespace RotationMixing

noncomputable section

def haarBallAsymptoticConstant (R a : ℝ) : ℝ :=
  let t := 1 - R ^ 2 / 2
  let s := haarSmallBallSlope t a
  (- (s * (2 - s) / 4)) * Real.log (1 - a ^ 2)

theorem haarBallAsymptoticConstant_pos {R a : ℝ}
    (hR0 : 0 < R) (ha0 : 0 < a) (haR : a < 1 - R ^ 2 / 2) :
    0 < haarBallAsymptoticConstant R a := by
  let t := 1 - R ^ 2 / 2
  let s := haarSmallBallSlope t a
  let b := 1 - a ^ 2
  have ht1 : t < 1 := by dsimp [t]; nlinarith [sq_pos_of_pos hR0]
  have ha1 : a < 1 := haR.trans ht1
  have hs0 : 0 < s := by
    dsimp [s]
    exact div_pos (sub_pos.mpr haR) (sub_pos.mpr ha1)
  have hs1 : s < 1 := haarSmallBallSlope_lt_one ht1 ha1
  have hb0 : 0 < b := by dsimp [b]; nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have hb1 : b < 1 := by dsimp [b]; nlinarith [sq_pos_of_pos ha0]
  have hlog : Real.log b < 0 := Real.log_neg hb0 hb1
  change (- (s * (2 - s) / 4)) * Real.log b > 0
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos
    (div_pos (mul_pos hs0 (sub_pos.mpr (by linarith))) (by norm_num))) hlog

theorem log_haarTraceUnionBound (n : ℕ) {t a : ℝ}
    (hb : 0 < 1 - a ^ 2) :
    Real.log (haarTraceUnionBound n t a) =
      ((n - haarSmallBallIndex n t a : ℕ) : ℝ) * Real.log 2 +
        ((haarSmallBallIndex n t a : ℝ) *
          (2 * (n : ℝ) - haarSmallBallIndex n t a - 1) / 4) *
          Real.log (1 - a ^ 2) := by
  rw [haarTraceUnionBound]
  rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hb _).ne']
  rw [Real.log_pow, Real.log_rpow hb]

def haarSmallBallBoundReal (n : ℕ) (R a : ℝ) : ℝ :=
  min 1 (haarTraceUnionBound n (1 - R ^ 2 / 2) a)

theorem ofReal_haarSmallBallBoundReal (n : ℕ) (R a : ℝ) :
    ENNReal.ofReal (haarSmallBallBoundReal n R a) =
      haarSmallBallBound n R a := by
  simp only [haarSmallBallBoundReal, haarSmallBallBound,
    haarTraceSmallBallBound]
  rw [ENNReal.ofReal_min]
  norm_num

/-- The manuscript's precise quadratic coefficient, with a completely
explicit linear remainder. -/
theorem eventually_log_haarSmallBallBoundReal_le_explicit
    {R a : ℝ} (hR0 : 0 < R) (ha0 : 0 < a)
    (haR : a < 1 - R ^ 2 / 2) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (haarSmallBallBoundReal n R a) ≤
        -haarBallAsymptoticConstant R a * (n : ℝ) ^ 2 +
          (Real.log 2 - Real.log (1 - a ^ 2) / 2) * (n : ℝ) := by
  let t : ℝ := 1 - R ^ 2 / 2
  let s : ℝ := haarSmallBallSlope t a
  let b : ℝ := 1 - a ^ 2
  have ht1 : t < 1 := by dsimp [t]; nlinarith [sq_pos_of_pos hR0]
  have ha1 : a < 1 := haR.trans ht1
  have hs0 : 0 < s := by
    dsimp [s]
    exact div_pos (sub_pos.mpr haR) (sub_pos.mpr ha1)
  have hs1 : s < 1 := haarSmallBallSlope_lt_one ht1 ha1
  have hb0 : 0 < b := by
    dsimp [b]
    nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith [sq_pos_of_pos ha0]
  have hlogb : Real.log b < 0 := Real.log_neg hb0 hb1
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 / s ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hlarge] with n hn
  let k : ℕ := haarSmallBallIndex n t a
  let e : ℝ := (k : ℝ) * (2 * (n : ℝ) - k - 1) / 4
  have hsn : 1 ≤ s * (n : ℝ) := by
    exact (div_le_iff₀ hs0).mp hn |>.trans_eq (mul_comm _ _)
  have hsn0 : 0 ≤ s * (n : ℝ) := zero_le_one.trans hsn
  have hk_le : (k : ℝ) ≤ s * (n : ℝ) := by
    dsimp only [k, s]
    exact Nat.floor_le (mul_nonneg hs0.le (by positivity))
  have hk_ge : s * (n : ℝ) - 1 ≤ (k : ℝ) := by
    have hlt : s * (n : ℝ) < (k : ℝ) + 1 := by
      dsimp only [k, s]
      exact Nat.lt_floor_add_one _
    linarith
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hq_ge : (2 - s) * (n : ℝ) - 1 ≤
      2 * (n : ℝ) - (k : ℝ) - 1 := by
    linarith
  have hq0 : 0 ≤ (2 - s) * (n : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ n := by
      have hsle : s ≤ 1 := hs1.le
      nlinarith
    nlinarith
  have he_lower :
      s * (2 - s) / 4 * (n : ℝ) ^ 2 - (n : ℝ) / 2 ≤ e := by
    have hmul :
        (s * (n : ℝ) - 1) * ((2 - s) * (n : ℝ) - 1) ≤
          (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) :=
      mul_le_mul hk_ge hq_ge hq0 hk0
    dsimp only [e]
    nlinarith [hmul]
  have hlogUnion :
      Real.log (haarTraceUnionBound n t a) =
        ((n - k : ℕ) : ℝ) * Real.log 2 + e * Real.log b := by
    simpa only [k, e, b] using
      (log_haarTraceUnionBound n (t := t) (a := a) hb0)
  have hfirst : ((n - k : ℕ) : ℝ) * Real.log 2 ≤
      (n : ℝ) * Real.log 2 := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k)
      (Real.log_nonneg (by norm_num))
  have hsecond : e * Real.log b ≤
      (s * (2 - s) / 4 * (n : ℝ) ^ 2 - (n : ℝ) / 2) *
        Real.log b :=
    mul_le_mul_of_nonpos_right he_lower hlogb.le
  have hUnionBound : Real.log (haarTraceUnionBound n t a) ≤
      -( - (s * (2 - s) / 4) * Real.log b) * (n : ℝ) ^ 2 +
        (Real.log 2 - Real.log b / 2) * (n : ℝ) := by
    rw [hlogUnion]
    calc
      ((n - k : ℕ) : ℝ) * Real.log 2 + e * Real.log b ≤
          (n : ℝ) * Real.log 2 +
            (s * (2 - s) / 4 * (n : ℝ) ^ 2 - (n : ℝ) / 2) *
              Real.log b := add_le_add hfirst hsecond
      _ = -( - (s * (2 - s) / 4) * Real.log b) * (n : ℝ) ^ 2 +
          (Real.log 2 - Real.log b / 2) * (n : ℝ) := by ring
  have hUnionPos : 0 < haarTraceUnionBound n t a := by
    rw [haarTraceUnionBound]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hb0 _)
  have hBallPos : 0 < haarSmallBallBoundReal n R a := by
    rw [haarSmallBallBoundReal]
    change 0 < min 1 (haarTraceUnionBound n t a)
    exact lt_min zero_lt_one hUnionPos
  have hlogBall : Real.log (haarSmallBallBoundReal n R a) ≤
      Real.log (haarTraceUnionBound n t a) :=
    Real.strictMonoOn_log.monotoneOn hBallPos hUnionPos (by
      rw [haarSmallBallBoundReal]
      exact min_le_right _ _)
  refine hlogBall.trans (hUnionBound.trans_eq ?_)
  simp only [haarBallAsymptoticConstant, t, s, b]

/-- At `R = 1/2` and `a = 3/4`, the asymptotic constant is exactly the
manuscript's `κ = (3/16) log (16/7)`. -/
theorem haarBallAsymptoticConstant_oneHalf_threeFourths :
    haarBallAsymptoticConstant (1 / 2 : ℝ) (3 / 4 : ℝ) =
      (3 / 16 : ℝ) * Real.log (16 / 7 : ℝ) := by
  norm_num [haarBallAsymptoticConstant, haarSmallBallSlope]
  rw [show (16 / 7 : ℝ) = (7 / 16 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

end

end RotationMixing

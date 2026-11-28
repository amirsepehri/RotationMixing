import RotationMixing.HaarSmallBall

/-!
# A dimension-sharp local power bound for Haar balls

For a normalized radius `R`, choose the moving cap threshold `a = 1 - n R²`.  The resulting
small-ball index is exactly `n - 1`, and the bound decays like
`R ^ (n(n-1)/2)`, the dimension of `O(n)`.  This is the local estimate needed by the
Hausdorff-dimension proof of singularity.
-/

open MeasureTheory Set
open scoped ENNReal

namespace RotationMixing

noncomputable section

/-- The moving threshold `a = 1 - n R²` makes the trace-counting slope independent of `R` and
selects exactly `n - 1` columns. -/
theorem haarSmallBallIndex_adaptive (n : ℕ) (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    haarSmallBallIndex n (1 - R ^ 2 / 2) (1 - (n : ℝ) * R ^ 2) = n - 1 := by
  have hnR : (0 : ℝ) < n := by positivity
  have hslope :
      haarSmallBallSlope (1 - R ^ 2 / 2) (1 - (n : ℝ) * R ^ 2) =
        1 - 1 / (2 * (n : ℝ)) := by
    unfold haarSmallBallSlope
    field_simp
    ring
  rw [haarSmallBallIndex, hslope]
  have harg : (1 - 1 / (2 * (n : ℝ))) * (n : ℝ) = (n : ℝ) - 1 / 2 := by
    field_simp
  rw [harg]
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply (Nat.floor_eq_iff (by linarith : 0 ≤ (n : ℝ) - 1 / 2)).2
  constructor
  · rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
    linarith
  · rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num

/-- Closed form of the adaptive small-ball expression. -/
theorem haarSmallBallBound_adaptive (n : ℕ) (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    haarSmallBallBound n R (1 - (n : ℝ) * R ^ 2) =
      min 1 (ENNReal.ofReal
        (2 * (1 - (1 - (n : ℝ) * R ^ 2) ^ 2) ^
          (((n : ℝ) - 1) * n / 4))) := by
  rw [haarSmallBallBound, haarTraceSmallBallBound, haarTraceUnionBound,
    haarSmallBallIndex_adaptive n hn hR]
  congr 2
  have hn1 : 1 ≤ n := by omega
  rw [Nat.sub_sub_self hn1]
  norm_num
  rw [Nat.cast_sub hn1]
  congr 1
  ring

/-- Dimension-sharp local power estimate for normalized Haar balls.  Its sole input is the
one-step conditional column estimate at the moving threshold. -/
theorem haarProbability_normalizedBallEvent_le_power (n : ℕ) (hn : 2 ≤ n)
    {R : ℝ} (hR : 0 < R) (hsmall : (n : ℝ) * R ^ 2 < 1)
    (hcolumn : HasOneStepHaarColumnCapBound
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (1 - (n : ℝ) * R ^ 2))
    (V : OrthogonalMatrix n) :
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (normalizedBallEvent V R) ≤
      ENNReal.ofReal
        (2 * (2 * (n : ℝ)) ^ (((n : ℝ) - 1) * n / 4) *
          R ^ ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
  have hRlt : R < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrtnonneg := Real.sqrt_nonneg (2 : ℝ)
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hRsq : R ^ 2 < 1 / (n : ℝ) := by
      apply (lt_div_iff₀ (by positivity)).2
      simpa [mul_comm] using hsmall
    have : R ^ 2 < 2 := lt_of_lt_of_le hRsq (by
      have : (1 : ℝ) / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hnreal
      linarith)
    nlinarith
  have ha0 : 0 < 1 - (n : ℝ) * R ^ 2 := by linarith
  have haR : 1 - (n : ℝ) * R ^ 2 < 1 - R ^ 2 / 2 := by
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR
    nlinarith
  have hmain := haarProbability_normalizedBallEvent_le_haarSmallBallBound
    (show 0 < n by omega) hR hRlt ha0 haR hcolumn V
  rw [haarSmallBallBound_adaptive n hn hR] at hmain
  refine hmain.trans (min_le_right _ _ |>.trans ?_)
  apply ENNReal.ofReal_le_ofReal
  let e : ℝ := ((n : ℝ) - 1) * n / 4
  have he : 0 ≤ e := by
    dsimp [e]
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have hb0 : 0 ≤ 1 - (1 - (n : ℝ) * R ^ 2) ^ 2 := by
    have ha1 : 1 - (n : ℝ) * R ^ 2 ≤ 1 := by
      have : 0 ≤ (n : ℝ) * R ^ 2 := mul_nonneg (by positivity) (sq_nonneg R)
      linarith
    nlinarith
  have hb : 1 - (1 - (n : ℝ) * R ^ 2) ^ 2 ≤
      2 * (n : ℝ) * R ^ 2 := by
    nlinarith [sq_nonneg ((n : ℝ) * R ^ 2)]
  have hrpow := Real.rpow_le_rpow hb0 hb he
  calc
    2 * (1 - (1 - (n : ℝ) * R ^ 2) ^ 2) ^ e ≤
        2 * (2 * (n : ℝ) * R ^ 2) ^ e := by gcongr
    _ = 2 * (2 * (n : ℝ)) ^ e *
        R ^ ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
      rw [show 2 * (n : ℝ) * R ^ 2 = (2 * (n : ℝ)) * R ^ 2 by ring]
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 * (n : ℝ)) (sq_nonneg R)]
      rw [← Real.rpow_two R, ← Real.rpow_mul hR.le]
      rw [← mul_assoc]
      congr 1
      dsimp [e]
      ring_nf

end

end RotationMixing

import RotationMixing.MainLower

/-!
# Fixed absolute-accuracy obstruction

This file proves the manuscript's fixed unnormalized Frobenius-accuracy lower bound at
linear depth constant `c_* = 1/100`.  It combines the sharp sampler cover with a shrinking
normalized Haar ball, whose unnormalized radius remains fixed.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

def absoluteDelta (n : ℕ) (eps : ℝ) : ℝ := eps / Real.sqrt n
def absoluteRadius (n : ℕ) (eps : ℝ) : ℝ := 3 * eps / Real.sqrt n
def absoluteCap (n : ℕ) (eps : ℝ) : ℝ := 1 - 9 * eps ^ 2 / n

theorem absolute_trace_threshold {n : ℕ} (hn : 0 < n) (eps : ℝ) :
    1 - absoluteRadius n eps ^ 2 / 2 = 1 - 9 * eps ^ 2 / (2 * n) := by
  have hs : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  simp only [absoluteRadius]
  field_simp
  nlinarith

theorem absoluteDelta_pos {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : 0 < eps) :
    0 < absoluteDelta n eps := by
  simp only [absoluteDelta]
  positivity

theorem absoluteRadius_pos {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : 0 < eps) :
    0 < absoluteRadius n eps := by
  simp only [absoluteRadius]
  positivity

theorem absoluteDelta_lt_radius {n : ℕ} (hn : 0 < n)
    {eps : ℝ} (heps : 0 < eps) :
    absoluteDelta n eps < absoluteRadius n eps := by
  simp only [absoluteDelta, absoluteRadius]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := by positivity
  apply (div_lt_div_iff_of_pos_right hsqrt).2
  linarith

theorem absoluteRadius_lt_sqrt_two {n : ℕ} (hn : 0 < n)
    {eps : ℝ} (heps : 0 < eps) (hlarge : 18 * eps ^ 2 ≤ (n : ℝ)) :
    absoluteRadius n eps < Real.sqrt 2 := by
  have hsqrtN : 0 < Real.sqrt (n : ℝ) := by positivity
  have hsqrtTwo : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsqrtNSq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  have hsqrtTwoSq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [absoluteRadius]
  apply (div_lt_iff₀ hsqrtN).2
  have hsq : (3 * eps) ^ 2 < (Real.sqrt 2 * Real.sqrt n) ^ 2 := by
    simp only [mul_pow, hsqrtTwoSq, hsqrtNSq]
    nlinarith [sq_pos_of_pos heps]
  exact (sq_lt_sq₀ (by positivity) (by positivity)).1 hsq

theorem absoluteCap_pos {n : ℕ} (hn : 0 < n)
    {eps : ℝ} (hlarge : 18 * eps ^ 2 ≤ (n : ℝ)) :
    0 < absoluteCap n eps := by
  simp only [absoluteCap]
  have hnR : (0 : ℝ) < n := by positivity
  have hhalf : 9 * eps ^ 2 / (n : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hnR).2
    nlinarith
  linarith

theorem absoluteCap_lt_one {n : ℕ} (hn : 0 < n)
    {eps : ℝ} (heps : 0 < eps) :
    absoluteCap n eps < 1 := by
  simp only [absoluteCap]
  have hnR : (0 : ℝ) < n := by positivity
  have hepsSq : 0 < eps ^ 2 := sq_pos_of_pos heps
  have hquot : 0 < 9 * eps ^ 2 / (n : ℝ) := by positivity
  linarith

theorem absoluteCap_lt_traceThreshold {n : ℕ} (hn : 0 < n)
    {eps : ℝ} (heps : 0 < eps) :
    absoluteCap n eps < 1 - absoluteRadius n eps ^ 2 / 2 := by
  rw [absolute_trace_threshold hn]
  simp only [absoluteCap]
  have hnR : (0 : ℝ) < n := by positivity
  have hepsSq : 0 < eps ^ 2 := sq_pos_of_pos heps
  have hquot : 0 < 9 * eps ^ 2 / (n : ℝ) := by positivity
  have heq : 9 * eps ^ 2 / (2 * (n : ℝ)) =
      (9 * eps ^ 2 / (n : ℝ)) / 2 := by ring
  rw [heq]
  linarith

theorem absoluteRadius_sub_delta_mul_sqrt {n : ℕ} (hn : 0 < n) (eps : ℝ) :
    (absoluteRadius n eps - absoluteDelta n eps) * Real.sqrt n = 2 * eps := by
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  simp only [absoluteRadius, absoluteDelta]
  field_simp
  ring

theorem absolute_slope_eq_half {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : eps ≠ 0) :
    haarSmallBallSlope (1 - absoluteRadius n eps ^ 2 / 2) (absoluteCap n eps) =
      1 / 2 := by
  rw [absolute_trace_threshold hn]
  simp only [haarSmallBallSlope, absoluteCap]
  have hnR : (n : ℝ) ≠ 0 := by positivity
  have hepssq : eps ^ 2 ≠ 0 := pow_ne_zero _ heps
  field_simp
  ring

theorem absolute_index_eq_half {n : ℕ} (hn : 0 < n) {eps : ℝ} (heps : eps ≠ 0) :
    haarSmallBallIndex n (1 - absoluteRadius n eps ^ 2 / 2) (absoluteCap n eps) =
      n / 2 := by
  rw [haarSmallBallIndex, absolute_slope_eq_half hn heps]
  have hfloor : ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ = n / 2 := by
    rw [show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
    exact Nat.floor_div_eq_div n 2
  exact hfloor

theorem absolute_base_le {n : ℕ} (hn : 0 < n) (eps : ℝ) :
    1 - absoluteCap n eps ^ 2 ≤ 18 * eps ^ 2 / n := by
  have hnR : (0 : ℝ) < n := by positivity
  simp only [absoluteCap]
  let q : ℝ := 9 * eps ^ 2 / n
  have hq : 0 ≤ q := by positivity
  have hmain : 1 - (1 - q) ^ 2 ≤ 2 * q := by
    nlinarith [sq_nonneg q]
  dsimp [q] at hmain
  ring_nf at hmain ⊢
  exact hmain

theorem half_exponent_lower {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) ^ 2 / 16 ≤
      ((n / 2 : ℕ) : ℝ) * (2 * (n : ℝ) - (n / 2 : ℕ) - 1) / 4 := by
  have hk_lower : (n : ℝ) / 3 ≤ (n / 2 : ℕ) := by
    have hsub : n - 1 ≤ 2 * (n / 2) := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ (2 * (n / 2) : ℕ) := by exact_mod_cast hsub
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at hcast
    norm_num at hcast
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hk_upper : ((n / 2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : n / 2 + 1 ≤ n)
  have hsecond : (n : ℝ) ≤ 2 * (n : ℝ) - (n / 2 : ℕ) - 1 := by linarith
  have hmul := mul_le_mul hk_lower hsecond (by positivity : 0 ≤ (n : ℝ))
    (by positivity : 0 ≤ ((n / 2 : ℕ) : ℝ))
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem absolute_haarSmallBallBound_le {n : ℕ} (hn : 4 ≤ n)
    {eps : ℝ} (heps : 0 < eps) (hlarge : 18 * eps ^ 2 ≤ n) :
    haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      ENNReal.ofReal
        ((2 : ℝ) ^ n * (18 * eps ^ 2 / n) ^ ((n : ℝ) ^ 2 / 16)) := by
  have hn0 : 0 < n := by omega
  have heps0 : eps ≠ 0 := ne_of_gt heps
  let q : ℝ := 18 * eps ^ 2 / n
  let e : ℝ := ((n / 2 : ℕ) : ℝ) *
    (2 * (n : ℝ) - (n / 2 : ℕ) - 1) / 4
  have hq0 : 0 < q := by
    dsimp [q]
    positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    exact (div_le_one (by positivity : (0 : ℝ) < n)).2 (by exact_mod_cast hlarge)
  have hbase0 : 0 ≤ 1 - absoluteCap n eps ^ 2 := by
    simp only [absoluteCap]
    let u : ℝ := 9 * eps ^ 2 / n
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hsmall : 9 * eps ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      have h := hlarge
      norm_num at h ⊢
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < n)).2 (by nlinarith)
    have hu2 : 0 ≤ 2 - u := by dsimp [u]; linarith
    have := mul_nonneg hu0 hu2
    dsimp [u] at this
    nlinarith
  have hbase : 1 - absoluteCap n eps ^ 2 ≤ q := by
    exact (absolute_base_le hn0 eps).trans_eq (by rfl)
  have he0 : 0 ≤ e := by
    dsimp [e]
    have hk : ((n / 2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : n / 2 + 1 ≤ n)
    have hsecond : 0 ≤ 2 * (n : ℝ) - (n / 2 : ℕ) - 1 := by
      have hnR : 0 ≤ (n : ℝ) := by positivity
      linarith
    positivity
  have heLower : (n : ℝ) ^ 2 / 16 ≤ e := half_exponent_lower hn
  have hbasepow :
      (1 - absoluteCap n eps ^ 2) ^ e ≤ q ^ ((n : ℝ) ^ 2 / 16) := by
    calc
      (1 - absoluteCap n eps ^ 2) ^ e ≤ q ^ e :=
        Real.rpow_le_rpow hbase0 hbase he0
      _ ≤ q ^ ((n : ℝ) ^ 2 / 16) :=
        Real.rpow_le_rpow_of_exponent_ge hq0 hq1 heLower
  have htwo : (2 : ℝ) ^ (n - n / 2) ≤ (2 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le n (n / 2))
  calc
    haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
        ENNReal.ofReal
          (haarTraceUnionBound n
            (1 - absoluteRadius n eps ^ 2 / 2) (absoluteCap n eps)) :=
      min_le_right _ _
    _ = ENNReal.ofReal
        ((2 : ℝ) ^ (n - n / 2) * (1 - absoluteCap n eps ^ 2) ^ e) := by
      congr 2
      rw [haarTraceUnionBound, absolute_index_eq_half hn0 heps0]
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * q ^ ((n : ℝ) ^ 2 / 16)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul htwo hbasepow (Real.rpow_nonneg hbase0 _) (by positivity)
    _ = ENNReal.ofReal
        ((2 : ℝ) ^ n * (18 * eps ^ 2 / n) ^ ((n : ℝ) ^ 2 / 16)) := by
      rfl

def absoluteCoverCard (n m : ℕ) (eps : ℝ) : ℕ :=
  Nat.factorial n ^ m *
    coverGridSize m (absoluteDelta n eps) ^ (m * (n - 1))

theorem absolute_coverGridSize_le_sq {n m : ℕ} (hn : 0 < n)
    (hm : m ≤ n) {eps : ℝ} (heps : 0 < eps)
    (hconstant : Real.pi * Real.sqrt 2 / eps ≤ Real.sqrt n) :
    coverGridSize m (absoluteDelta n eps) ≤ n ^ 2 := by
  rw [coverGridSize, Nat.ceil_le]
  have hsqrt : 0 < Real.sqrt (n : ℝ) := by positivity
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hrewrite : Real.pi * Real.sqrt 2 * (m : ℝ) /
      absoluteDelta n eps =
      (Real.pi * Real.sqrt 2 / eps) * (m : ℝ) * Real.sqrt n := by
    simp only [absoluteDelta]
    field_simp
  rw [hrewrite]
  calc
    (Real.pi * Real.sqrt 2 / eps) * (m : ℝ) * Real.sqrt n ≤
        Real.sqrt n * (n : ℝ) * Real.sqrt n := by
      gcongr
    _ = (n : ℝ) ^ 2 := by
      calc
        Real.sqrt n * (n : ℝ) * Real.sqrt n =
            (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
        _ = (n : ℝ) * n := by rw [Real.mul_self_sqrt (by positivity)]
        _ = (n : ℝ) ^ 2 := by ring
    _ = ((n ^ 2 : ℕ) : ℝ) := by norm_num

theorem absoluteCoverCard_le_power {n m : ℕ} (hn : 2 ≤ n)
    (hm : m ≤ n) {eps : ℝ} (heps : 0 < eps)
    (hconstant : Real.pi * Real.sqrt 2 / eps ≤ Real.sqrt n) :
    absoluteCoverCard n m eps ≤ n ^ (3 * m * n) := by
  have hq := absolute_coverGridSize_le_sq (by omega : 0 < n) hm heps hconstant
  have hfac : Nat.factorial n ≤ n ^ n := Nat.factorial_le_pow n
  have hfirst : Nat.factorial n ^ m ≤ (n ^ n) ^ m :=
    Nat.pow_le_pow_left hfac _
  have hsecond : coverGridSize m (absoluteDelta n eps) ^ (m * (n - 1)) ≤
      (n ^ 2) ^ (m * (n - 1)) := Nat.pow_le_pow_left hq _
  have hexp : n * m + 2 * (m * (n - 1)) ≤ 3 * m * n := by
    calc
      n * m + 2 * (m * (n - 1)) ≤ n * m + 2 * (m * n) := by
        gcongr
        exact Nat.sub_le n 1
      _ = 3 * m * n := by ring
  calc
    absoluteCoverCard n m eps ≤
        (n ^ n) ^ m * (n ^ 2) ^ (m * (n - 1)) :=
      Nat.mul_le_mul hfirst hsecond
    _ = n ^ (n * m + 2 * (m * (n - 1))) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ n ^ (3 * m * n) := Nat.pow_le_pow_right (by omega) hexp

theorem absolute_cover_mul_smallBall_le_exp {n m : ℕ} (hn : 4 ≤ n)
    (hm : 0 < m) (hdepth : 100 * m ≤ n)
    {eps : ℝ} (heps : 0 < eps)
    (hlarge : 18 * eps ^ 2 ≤ n)
    (hconstant : Real.pi * Real.sqrt 2 / eps ≤ Real.sqrt n)
    (hlog : 1 ≤ Real.log n)
    (hlinear : 400 * Real.log 2 ≤ n)
    (hfixed : (25 / 8 : ℝ) * max (Real.log (18 * eps ^ 2)) 0 ≤
      Real.log n) :
    (absoluteCoverCard n m eps : ℝ≥0∞) *
        haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      ENNReal.ofReal
        (Real.exp (-(1 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n)) := by
  have hn0 : 0 < n := by omega
  have hmle : m ≤ n := by omega
  have hcardNat := absoluteCoverCard_le_power (by omega : 2 ≤ n) hmle heps hconstant
  have hcard : (absoluteCoverCard n m eps : ℝ≥0∞) ≤
      ENNReal.ofReal ((n : ℝ) ^ (3 * m * n)) := by
    calc
      (absoluteCoverCard n m eps : ℝ≥0∞) ≤ (n ^ (3 * m * n) : ℕ) := by
        exact_mod_cast hcardNat
      _ = ENNReal.ofReal ((n : ℝ) ^ (3 * m * n)) := by norm_num
  have hball := absolute_haarSmallBallBound_le hn heps hlarge
  let C : ℝ := 18 * eps ^ 2
  let k : ℕ := 3 * m * n
  let E : ℝ := (k : ℝ) * Real.log n + (n : ℝ) * Real.log 2 +
    ((n : ℝ) ^ 2 / 16) * (Real.log C - Real.log n)
  have hnR : (0 : ℝ) < n := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hq : 0 < C / n := div_pos hC hnR
  have hkbound : (k : ℝ) ≤ (3 / 100 : ℝ) * (n : ℝ) ^ 2 := by
    have hdR : (100 : ℝ) * m ≤ n := by exact_mod_cast hdepth
    have hmul := mul_le_mul_of_nonneg_right hdR (show (0 : ℝ) ≤ n by positivity)
    dsimp [k]
    push_cast
    nlinarith
  have htermK : (k : ℝ) * Real.log n ≤
      (3 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n :=
    mul_le_mul_of_nonneg_right hkbound (le_trans (by norm_num) hlog)
  have htermTwo : (n : ℝ) * Real.log 2 ≤
      (1 / 400 : ℝ) * (n : ℝ) ^ 2 * Real.log n := by
    have hlin : (400 : ℝ) * Real.log 2 ≤ n := by exact_mod_cast hlinear
    have hfirst : (n : ℝ) * Real.log 2 ≤ (n : ℝ) ^ 2 / 400 := by
      have := mul_le_mul_of_nonneg_left hlin (show (0 : ℝ) ≤ n by positivity)
      nlinarith
    have hsecond : (n : ℝ) ^ 2 / 400 ≤
        (1 / 400 : ℝ) * (n : ℝ) ^ 2 * Real.log n := by
      have hnSq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact hfirst.trans hsecond
  have hlogC : Real.log C ≤ (8 / 25 : ℝ) * Real.log n := by
    have hlemax : Real.log C ≤ max (Real.log C) 0 := le_max_left _ _
    have hscaled := mul_le_mul_of_nonneg_left hlemax (by norm_num : (0 : ℝ) ≤ 25 / 8)
    have := hscaled.trans (by simpa [C] using hfixed)
    nlinarith
  have htermC : ((n : ℝ) ^ 2 / 16) * Real.log C ≤
      (1 / 50 : ℝ) * (n : ℝ) ^ 2 * Real.log n := by
    have hnSq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hE : E ≤ -(1 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n := by
    dsimp [E]
    nlinarith
  have hpowN : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log n) := by
    calc
      (n : ℝ) ^ k = (n : ℝ) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.exp (Real.log n * (k : ℝ)) := Real.rpow_def_of_pos hnR _
      _ = Real.exp ((k : ℝ) * Real.log n) :=
        congrArg Real.exp (mul_comm _ _)
  have hpowTwo : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
    calc
      (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ = Real.exp (Real.log 2 * (n : ℝ)) :=
        Real.rpow_def_of_pos (by norm_num) _
      _ = Real.exp ((n : ℝ) * Real.log 2) :=
        congrArg Real.exp (mul_comm _ _)
  calc
    (absoluteCoverCard n m eps : ℝ≥0∞) *
        haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      ENNReal.ofReal ((n : ℝ) ^ k) *
        ENNReal.ofReal
          ((2 : ℝ) ^ n * (C / n) ^ ((n : ℝ) ^ 2 / 16)) := by
      exact mul_le_mul hcard hball bot_le bot_le
    _ = ENNReal.ofReal (Real.exp E) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) ^ k)]
      congr 2
      rw [Real.rpow_def_of_pos hq]
      rw [hpowN, hpowTwo]
      rw [← Real.exp_add, ← Real.exp_add]
      dsimp [E]
      rw [Real.log_div hC.ne' hnR.ne']
      ring_nf
    _ ≤ ENNReal.ofReal
        (Real.exp (-(1 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hE)

/-! ## The uniform asymptotic estimate -/

/-- The dimension-only upper bound obtained above tends to zero. -/
theorem tendsto_absoluteExponentialBound_zero :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal
      (Real.exp (-(1 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n)))
      atTop (nhds 0) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnSq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop := by
    simpa only [pow_two] using hn.atTop_mul_atTop₀ hn
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hproduct : Tendsto
      (fun n : ℕ ↦ (n : ℝ) ^ 2 * Real.log n) atTop atTop :=
    hnSq.atTop_mul_atTop₀ hlog
  have hnegative : Tendsto
      (fun n : ℕ ↦ -(1 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n)
      atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hproduct
    have hscaled := hneg.const_mul_atBot (show 0 < (1 / 100 : ℝ) by norm_num)
    simpa only [Function.comp_apply, mul_neg, neg_mul, mul_assoc] using hscaled
  simpa [Function.comp_def] using
    ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hnegative)

/-- Dimension inequalities needed by the fixed-accuracy estimate.  For fixed positive
`eps`, every field holds eventually. -/
structure AbsoluteLowerConditions (n : ℕ) (eps : ℝ) : Prop where
  four_le : 4 ≤ n
  ball_scale : 18 * eps ^ 2 ≤ (n : ℝ)
  grid_scale : Real.pi * Real.sqrt 2 / eps ≤ Real.sqrt n
  one_le_log : 1 ≤ Real.log n
  linear_absorbs_two : 400 * Real.log 2 ≤ (n : ℝ)
  fixed_term_absorbed :
    (25 / 8 : ℝ) * max (Real.log (18 * eps ^ 2)) 0 ≤ Real.log n
  exponential_lt_half :
    ENNReal.ofReal
      (Real.exp (-(1 / 100 : ℝ) * (n : ℝ) ^ 2 * Real.log n)) < 1 / 2

/-- All auxiliary dimension bounds in `AbsoluteLowerConditions` hold eventually. -/
theorem eventually_absoluteLowerConditions (eps : ℝ) :
    ∀ᶠ n : ℕ in atTop, AbsoluteLowerConditions n eps := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hn
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hn
  have hfour : ∀ᶠ n : ℕ in atTop, 4 ≤ n :=
    eventually_atTop.2 ⟨4, fun n hn ↦ hn⟩
  have hball := hn.eventually_ge_atTop (18 * eps ^ 2)
  have hgrid := hsqrt.eventually_ge_atTop (Real.pi * Real.sqrt 2 / eps)
  have hlogOne := hlog.eventually_ge_atTop 1
  have hlinear := hn.eventually_ge_atTop (400 * Real.log 2)
  have hfixed := hlog.eventually_ge_atTop
    ((25 / 8 : ℝ) * max (Real.log (18 * eps ^ 2)) 0)
  have hhalf := tendsto_absoluteExponentialBound_zero.eventually_lt_const
    (by norm_num : (0 : ℝ≥0∞) < 1 / 2)
  filter_upwards [hfour, hball, hgrid, hlogOne, hlinear, hfixed, hhalf] with
    n hn4 hnball hngrid hnlog hnlinear hnfixed hnhalf
  exact ⟨hn4, hnball, hngrid, hnlog, hnlinear, hnfixed, hnhalf⟩

/-- At any dimension satisfying `AbsoluteLowerConditions`, every positive depth with
`100 * m ≤ d + 1` remains more than `eps` from Haar in unnormalized Frobenius `W₁`.
The statement is uniform over deterministic insertions and starting matrices. -/
theorem absoluteLowerPointwise
    {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps) (hc : AbsoluteLowerConditions (d + 1) eps)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_processSupport_cover_sharp hd hm
      (absoluteDelta_pos (n := d + 1) (by omega) heps) A x
  have hcard : Z.card ≤ absoluteCoverCard (d + 1) m eps := by
    simpa [absoluteCoverCard] using hZcard
  let B := haarSmallBallBound (d + 1)
    (absoluteRadius (d + 1) eps) (absoluteCap (d + 1) eps)
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (absoluteRadius (d + 1) eps)) ≤ B := by
    intro z _hz
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound (by omega)
      (absoluteRadius_pos (by omega) heps)
      (absoluteRadius_lt_sqrt_two (by omega) heps hc.ball_scale)
      (absoluteCap_pos (by omega) hc.ball_scale)
      (absoluteCap_lt_traceThreshold (by omega) heps)
      (orthogonalHaar_hasOneStepHaarColumnCapBound
        (absoluteCap_pos (by omega) hc.ball_scale)
        (absoluteCap_lt_one (by omega) heps)) z
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (absoluteCoverCard (d + 1) m eps : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hcoverProduct := absolute_cover_mul_smallBall_le_exp
    hc.four_le hm hdepth heps hc.ball_scale hc.grid_scale hc.one_le_log
      hc.linear_absorbs_two hc.fixed_term_absorbed
  have hactual : (Z.card : ℝ≥0∞) * B < 1 / 2 := by
    calc
      (Z.card : ℝ≥0∞) * B ≤
          (absoluteCoverCard (d + 1) m eps : ℝ≥0∞) * B :=
        mul_le_mul_of_nonneg_right hcardENN bot_le
      _ ≤ ENNReal.ofReal
          (Real.exp (-(1 / 100 : ℝ) * ((d + 1 : ℕ) : ℝ) ^ 2 *
            Real.log ((d + 1 : ℕ) : ℝ))) := by simpa [B] using hcoverProduct
      _ < 1 / 2 := hc.exponential_lt_half
  have hactualOne : (Z.card : ℝ≥0∞) * B ≤ 1 :=
    hactual.le.trans (by norm_num)
  have hremain : (1 / 2 : ℝ≥0∞) <
      1 - min 1 ((Z.card : ℝ≥0∞) * B) := by
    rw [min_eq_right hactualOne]
    have hnot : ¬ (1 - (Z.card : ℝ≥0∞) * B ≤
        1 - (1 / 2 : ℝ≥0∞)) := by
      rw [ENNReal.sub_le_sub_iff_left (by norm_num) (by simp)]
      exact not_le_of_gt hactual
    have hstrict : 1 - (1 / 2 : ℝ≥0∞) <
        1 - (Z.card : ℝ≥0∞) * B := lt_of_not_ge hnot
    norm_num at hstrict
    simpa only [one_div] using hstrict
  have hsep := normalizedFiniteNetSeparationWasserstein (n := d + 1) (by omega)
    (source := processLaw d m A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_samplerRange d m A x)
    (processLaw_samplerRange_eq_one d m A x)
    (absoluteDelta_pos (by omega) heps).le
    (absoluteDelta_lt_radius (by omega) heps)
    (by simpa [samplerRange, processSupport] using hnet)
    hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal (2 * eps) *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
      frobeniusWasserstein 1 (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
    rw [absoluteRadius_sub_delta_mul_sqrt (n := d + 1) (by omega) eps] at hsep
    simpa [frobeniusWasserstein] using hsep
  have hscale : ENNReal.ofReal eps =
      ENNReal.ofReal (2 * eps) * (1 / 2 : ℝ≥0∞) := by
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * eps)]
    congr 1
    ring
  rw [hscale]
  exact (ENNReal.mul_lt_mul_right (by positivity) ENNReal.ofReal_ne_top hremain).trans_le hsep'

/-- Monotonicity from Frobenius `W₁` to `W₂` on the orthogonal group. -/
theorem frobeniusWasserstein_one_le_two {n : ℕ}
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) :
    frobeniusWasserstein 1 n μ ν ≤ frobeniusWasserstein 2 n μ ν := by
  unfold frobeniusWasserstein
  let instP : PseudoEMetricSpace (OrthogonalMatrix n) :=
    @instPseudoEMetricSpaceSubtype _ _ inferInstance
  let instU : UniformSpace (OrthogonalMatrix n) :=
    @PseudoEMetricSpace.toUniformSpace _ instP
  let instT : TopologicalSpace (OrthogonalMatrix n) :=
    @UniformSpace.toTopologicalSpace _ instU
  have hb : @BorelSpace (OrthogonalMatrix n) instT
      (orthogonalGroupMeasurableSpace n) := ⟨rfl⟩
  have hsc : @SecondCountableTopology (OrthogonalMatrix n) instT := by
    exact orthogonalGroupSecondCountableTopology n
  exact @wasserstein_one_le_wasserstein_two _ instP
    (orthogonalGroupMeasurableSpace n) hb hsc μ ν

/-- **Fixed absolute-accuracy obstruction in `W₁`.**  For every fixed `eps > 0`,
eventually in matrix order `d + 1`, every depth `m ≥ 1` satisfying
`100 * m ≤ d + 1` and every deterministic insertion/start choice remains more than
`eps` from Haar in unnormalized Frobenius `W₁`. -/
theorem eventually_absoluteLower_wasserstein_one {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 1 (d + 1) (processLaw d m A x)
            (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hconditions : ∀ᶠ d : ℕ in atTop, AbsoluteLowerConditions (d + 1) eps :=
    (tendsto_add_atTop_nat 1).eventually (eventually_absoluteLowerConditions eps)
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hconditions, hdpos] with d hc hd
  intro m hm hdepth A x
  exact absoluteLowerPointwise hd hm hdepth heps hc A x

/-- The fixed absolute-accuracy obstruction in Frobenius `W₂`, obtained from `W₁ ≤ W₂`. -/
theorem eventually_absoluteLower_wasserstein_two {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
            (haarProbability (OrthogonalMatrix (d + 1))) := by
  filter_upwards [eventually_absoluteLower_wasserstein_one heps] with d hd
  intro m hm hdepth A x
  exact (hd m hm hdepth A x).trans_le
    (frobeniusWasserstein_one_le_two _ _)

/-- **The manuscript's fixed absolute-accuracy lower bound with `c_* = 1/100`.**
Eventually in matrix order `d + 1`, simultaneously for every `m ≥ 1` with
`100 * m ≤ d + 1` and every deterministic choice, both unnormalized Frobenius
Wasserstein distances are strictly larger than `eps`. -/
theorem absoluteAccuracy_obstruction {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
            frobeniusWasserstein 1 (d + 1) (processLaw d m A x)
              (haarProbability (OrthogonalMatrix (d + 1))) ∧
          ENNReal.ofReal eps <
            frobeniusWasserstein 2 (d + 1) (processLaw d m A x)
              (haarProbability (OrthogonalMatrix (d + 1))) := by
  filter_upwards [eventually_absoluteLower_wasserstein_one heps,
      eventually_absoluteLower_wasserstein_two heps] with d hW1 hW2
  intro m hm hdepth A x
  exact ⟨hW1 m hm hdepth A x, hW2 m hm hdepth A x⟩



end
end RotationMixing

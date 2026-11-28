import RotationMixing.AbsoluteLower
import RotationMixing.HaarBallAsymptotic

/-!
# Exact coefficients in the fixed-absolute-accuracy entropy argument

This module records the three coefficient surfaces displayed in
`(absolutelogentropy)`, `(absoluteballrate)`, and
`(absoluteseparationrate)`.  The remainder constants are explicit and depend
only on the fixed accuracy, while all depth bounds are uniform in the regime
`100 * m ≤ n`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- The accuracy-dependent constant in the absolute support-entropy bound. -/
def absoluteEntropyRemainder (eps : ℝ) : ℝ :=
  Real.log (1 + Real.pi * Real.sqrt 2 / eps)

/-- The exact exponent obtained from `k = floor (n / 2)` in the shrinking
Haar-ball estimate. -/
def absoluteHalfExponent (n : ℕ) : ℝ :=
  ((n / 2 : ℕ) : ℝ) *
    (2 * (n : ℝ) - (n / 2 : ℕ) - 1) / 4

/-- The real envelope denoted `B_{n,eps}` in the absolute-accuracy proof. -/
def absoluteHaarBallEnvelopeReal (n : ℕ) (eps : ℝ) : ℝ :=
  min 1
    ((2 : ℝ) ^ (n - n / 2) *
      (18 * eps ^ 2 / n) ^ absoluteHalfExponent n)

/-- An explicit `O_eps(n^2)` coefficient for the shrinking Haar-ball
logarithm. -/
def absoluteBallRemainder (eps : ℝ) : ℝ :=
  Real.log 2 + 1 / 2 +
    (1 / 2) * max (Real.log (18 * eps ^ 2)) 0

/-- The explicit `O_eps(n^2)` coefficient after combining support entropy
with the shrinking Haar-ball estimate at depth at most `n / 100`. -/
def absoluteSeparationRemainder (eps : ℝ) : ℝ :=
  absoluteBallRemainder eps + absoluteEntropyRemainder eps / 100

theorem absoluteEntropyRemainder_nonneg {eps : ℝ} (heps : 0 < eps) :
    0 ≤ absoluteEntropyRemainder eps := by
  apply Real.log_nonneg
  have : 0 ≤ Real.pi * Real.sqrt 2 / eps := by positivity
  linarith

theorem absoluteBallRemainder_nonneg (eps : ℝ) :
    0 ≤ absoluteBallRemainder eps := by
  dsimp [absoluteBallRemainder]
  have hlogTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmax : 0 ≤ max (Real.log (18 * eps ^ 2)) 0 := le_max_right _ _
  positivity

theorem absoluteSeparationRemainder_nonneg {eps : ℝ} (heps : 0 < eps) :
    0 ≤ absoluteSeparationRemainder eps := by
  exact add_nonneg (absoluteBallRemainder_nonneg eps)
    (div_nonneg (absoluteEntropyRemainder_nonneg heps) (by norm_num))

/-- The floor error in the Haar exponent is only linear; the quadratic
coefficient is exactly `3/16`. -/
theorem absoluteHalfExponent_lower {n : ℕ} (hn : 2 ≤ n) :
    (3 / 16 : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) / 2 ≤
      absoluteHalfExponent n := by
  let k : ℝ := (n / 2 : ℕ)
  have hdivLowerNat : n ≤ 2 * (n / 2) + 1 := by omega
  have hdivUpperNat : 2 * (n / 2) ≤ n := by omega
  have hdivLower : (n : ℝ) ≤ 2 * k + 1 := by
    dsimp [k]
    exact_mod_cast hdivLowerNat
  have hdivUpper : 2 * k ≤ (n : ℝ) := by
    dsimp [k]
    exact_mod_cast hdivUpperNat
  have hkLower : ((n : ℝ) - 1) / 2 ≤ k := by linarith
  have hkUpper : k ≤ (n : ℝ) / 2 := by linarith
  have hsecondLower :
      3 * (n : ℝ) / 2 - 1 ≤ 2 * (n : ℝ) - k - 1 := by
    linarith
  have hleft0 : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsecond0 : 0 ≤ 3 * (n : ℝ) / 2 - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hmul :
      (((n : ℝ) - 1) / 2) * (3 * (n : ℝ) / 2 - 1) ≤
        k * (2 * (n : ℝ) - k - 1) :=
    mul_le_mul hkLower hsecondLower hsecond0 (by positivity)
  dsimp [absoluteHalfExponent, k]
  nlinarith [hmul]

theorem absoluteHalfExponent_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ absoluteHalfExponent n := by
  let k : ℝ := (n / 2 : ℕ)
  have hk0 : 0 ≤ k := by positivity
  have hkHalf : 2 * k ≤ (n : ℝ) := by
    dsimp [k]
    exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsecond0 : 0 ≤ 2 * (n : ℝ) - k - 1 := by linarith
  dsimp [absoluteHalfExponent, k]
  positivity

theorem absoluteHalfExponent_upper {n : ℕ} (hn : 2 ≤ n) :
    absoluteHalfExponent n ≤ (n : ℝ) ^ 2 / 2 := by
  let k : ℝ := (n / 2 : ℕ)
  have hk0 : 0 ≤ k := by positivity
  have hk : k ≤ (n : ℝ) := by
    dsimp [k]
    exact_mod_cast (Nat.div_le_self n 2)
  have hsecond0 : 0 ≤ 2 * (n : ℝ) - k - 1 := by
    have hkHalf : 2 * k ≤ (n : ℝ) := by
      dsimp [k]
      exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsecond : 2 * (n : ℝ) - k - 1 ≤ 2 * (n : ℝ) := by
    linarith
  have hmul :
      k * (2 * (n : ℝ) - k - 1) ≤
        (n : ℝ) * (2 * (n : ℝ)) :=
    mul_le_mul hk hsecond hsecond0 (by positivity)
  dsimp [absoluteHalfExponent, k]
  nlinarith [hmul]

/-! ## The `5/2` support-entropy coefficient -/

/-- Finite form of the elementary ceiling estimate behind
`(absolutelogentropy)`. -/
theorem absolute_coverGridSize_le_threeHalves
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {eps : ℝ} (heps : 0 < eps) :
    (coverGridSize m (absoluteDelta n eps) : ℝ) ≤
      (1 + Real.pi * Real.sqrt 2 / eps) *
        (n : ℝ) * Real.sqrt n := by
  have hnR : (0 : ℝ) < n := by positivity
  have hsqrt : 0 < Real.sqrt (n : ℝ) := by positivity
  have hsqrtOne : 1 ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hone : 1 ≤ (n : ℝ) * Real.sqrt n := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (n : ℝ) * Real.sqrt n :=
        mul_le_mul (by exact_mod_cast hn) hsqrtOne zero_le_one (by positivity)
  let c : ℝ := Real.pi * Real.sqrt 2 / eps
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hdelta : 0 < absoluteDelta n eps :=
    absoluteDelta_pos (by omega) heps
  have harg0 : 0 ≤ Real.pi * Real.sqrt 2 * (m : ℝ) /
      absoluteDelta n eps := by
    exact div_nonneg (by positivity) hdelta.le
  have hceil :
      (coverGridSize m (absoluteDelta n eps) : ℝ) ≤
        Real.pi * Real.sqrt 2 * (m : ℝ) / absoluteDelta n eps + 1 := by
    rw [coverGridSize]
    exact (Nat.ceil_lt_add_one harg0).le
  have hrewrite :
      Real.pi * Real.sqrt 2 * (m : ℝ) / absoluteDelta n eps =
        c * (m : ℝ) * Real.sqrt n := by
    dsimp [absoluteDelta, c]
    field_simp
  rw [hrewrite] at hceil
  calc
    (coverGridSize m (absoluteDelta n eps) : ℝ) ≤
        c * (m : ℝ) * Real.sqrt n + 1 := hceil
    _ ≤ c * (n : ℝ) * Real.sqrt n +
        (n : ℝ) * Real.sqrt n := by
      gcongr
    _ = (1 + Real.pi * Real.sqrt 2 / eps) *
        (n : ℝ) * Real.sqrt n := by
      dsimp [c]
      ring

/-- Logarithmic ceiling estimate with its exact `3/2` power of `n`. -/
theorem log_absolute_coverGridSize_le
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {eps : ℝ} (heps : 0 < eps) :
    Real.log (coverGridSize m (absoluteDelta n eps) : ℝ) ≤
      absoluteEntropyRemainder eps + (3 / 2 : ℝ) * Real.log n := by
  have hq : 0 < coverGridSize m (absoluteDelta n eps) :=
    coverGridSize_pos hm (absoluteDelta_pos (by omega) heps)
  have hqR : (0 : ℝ) < coverGridSize m (absoluteDelta n eps) := by
    exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by positivity
  have hsqrt : 0 < Real.sqrt (n : ℝ) := by positivity
  have hK : 0 < 1 + Real.pi * Real.sqrt 2 / eps := by positivity
  have hbound := absolute_coverGridSize_le_threeHalves hn hm hmn heps
  have hlog := Real.log_le_log hqR hbound
  rw [Real.log_mul (mul_pos hK hnR).ne' hsqrt.ne',
    Real.log_mul hK.ne' hnR.ne', Real.log_sqrt hnR.le] at hlog
  dsimp [absoluteEntropyRemainder]
  linarith

/-- Exact finite form of `(absolutelogentropy)`: the coefficient of
`m n log n` is `5/2`, and the remainder constant is independent of `m` and
`n`. -/
theorem log_absoluteCoverCard_le_five_halves
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {eps : ℝ} (heps : 0 < eps) :
    Real.log (absoluteCoverCard n m eps : ℝ) ≤
      (5 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Real.log n +
        absoluteEntropyRemainder eps * (m : ℝ) * (n : ℝ) := by
  let q : ℕ := coverGridSize m (absoluteDelta n eps)
  have hq : 0 < q := by
    dsimp [q]
    exact coverGridSize_pos hm (absoluteDelta_pos (by omega) heps)
  have hfac : 0 < Nat.factorial n := Nat.factorial_pos n
  have hfacR : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast hfac.ne'
  have hqActual : 0 < coverGridSize m (absoluteDelta n eps) := by
    simpa only [q] using hq
  have hqR : (coverGridSize m (absoluteDelta n eps) : ℝ) ≠ 0 := by
    exact_mod_cast hqActual.ne'
  have hnR : (0 : ℝ) < n := by positivity
  have hlogn : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hfacBoundNat : Nat.factorial n ≤ n ^ n := Nat.factorial_le_pow n
  have hfacBound : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast hfacBoundNat
  have hlogfac : Real.log (Nat.factorial n : ℝ) ≤
      (n : ℝ) * Real.log n := by
    have h := Real.log_le_log (by exact_mod_cast hfac) hfacBound
    rw [Real.log_pow] at h
    exact h
  have hlogq : Real.log (q : ℝ) ≤
      absoluteEntropyRemainder eps + (3 / 2 : ℝ) * Real.log n := by
    simpa [q] using log_absolute_coverGridSize_le hn hm hmn heps
  have hC0 := absoluteEntropyRemainder_nonneg heps
  have hgridLog0 :
      0 ≤ absoluteEntropyRemainder eps + (3 / 2 : ℝ) * Real.log n := by
    positivity
  have hmnsubNat : m * (n - 1) ≤ m * n :=
    Nat.mul_le_mul_left m (Nat.sub_le n 1)
  have hmnsub : ((m * (n - 1) : ℕ) : ℝ) ≤ (m : ℝ) * (n : ℝ) := by
    exact_mod_cast hmnsubNat
  have hlogExpand :
      Real.log (absoluteCoverCard n m eps : ℝ) =
        (m : ℝ) * Real.log (Nat.factorial n : ℝ) +
          ((m * (n - 1) : ℕ) : ℝ) * Real.log (q : ℝ) := by
    rw [absoluteCoverCard]
    push_cast
    rw [Real.log_mul (pow_ne_zero _ hfacR) (pow_ne_zero _ hqR),
      Real.log_pow, Real.log_pow]
    simp only [q, Nat.cast_mul]
  rw [hlogExpand]
  calc
    (m : ℝ) * Real.log (Nat.factorial n : ℝ) +
        ((m * (n - 1) : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      (m : ℝ) * ((n : ℝ) * Real.log n) +
        ((m * (n - 1) : ℕ) : ℝ) *
          (absoluteEntropyRemainder eps + (3 / 2 : ℝ) * Real.log n) := by
      gcongr
    _ ≤ (m : ℝ) * ((n : ℝ) * Real.log n) +
        ((m : ℝ) * (n : ℝ)) *
          (absoluteEntropyRemainder eps + (3 / 2 : ℝ) * Real.log n) := by
      gcongr
    _ = (5 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Real.log n +
        absoluteEntropyRemainder eps * (m : ℝ) * (n : ℝ) := by ring

/-! ## The `3/16` shrinking Haar-ball coefficient -/

theorem absoluteHaarBallEnvelopeReal_pos
    {n : ℕ} (hn : 1 ≤ n) {eps : ℝ} (heps : 0 < eps) :
    0 < absoluteHaarBallEnvelopeReal n eps := by
  have hq : 0 < 18 * eps ^ 2 / (n : ℝ) := by positivity
  have hunion : 0 < (2 : ℝ) ^ (n - n / 2) *
      (18 * eps ^ 2 / n) ^ absoluteHalfExponent n :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hq _)
  rw [absoluteHaarBallEnvelopeReal]
  exact lt_min zero_lt_one hunion

theorem absoluteHaarBallEnvelopeReal_nonneg
    (n : ℕ) (eps : ℝ) :
    0 ≤ absoluteHaarBallEnvelopeReal n eps := by
  rw [absoluteHaarBallEnvelopeReal]
  exact le_min zero_le_one (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _))

/-- The exact finite shrinking-ball bound, before any floor-error
asymptotics.  This is the quantity `B_{n,eps}` in the manuscript. -/
theorem absolute_haarSmallBallBound_le_envelope
    {n : ℕ} (hn : 4 ≤ n) {eps : ℝ} (heps : 0 < eps)
    (hlarge : 18 * eps ^ 2 ≤ (n : ℝ)) :
    haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      ENNReal.ofReal (absoluteHaarBallEnvelopeReal n eps) := by
  have hn0 : 0 < n := by omega
  have hbase0 : 0 ≤ 1 - absoluteCap n eps ^ 2 := by
    simp only [absoluteCap]
    let u : ℝ := 9 * eps ^ 2 / n
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have huHalf : u ≤ 1 / 2 := by
      dsimp [u]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < n)).2
      nlinarith
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr (by linarith : u ≤ 2))]
  have hbase : 1 - absoluteCap n eps ^ 2 ≤ 18 * eps ^ 2 / n :=
    absolute_base_le hn0 eps
  have hexp0 : 0 ≤ absoluteHalfExponent n :=
    absoluteHalfExponent_nonneg (by omega)
  have hpow :
      (1 - absoluteCap n eps ^ 2) ^ absoluteHalfExponent n ≤
        (18 * eps ^ 2 / n) ^ absoluteHalfExponent n :=
    Real.rpow_le_rpow hbase0 hbase hexp0
  rw [← ofReal_haarSmallBallBoundReal]
  apply ENNReal.ofReal_le_ofReal
  rw [haarSmallBallBoundReal, absoluteHaarBallEnvelopeReal]
  apply min_le_min_left
  rw [haarTraceUnionBound, absolute_index_eq_half hn0 heps.ne']
  change (2 : ℝ) ^ (n - n / 2) *
      (1 - absoluteCap n eps ^ 2) ^ absoluteHalfExponent n ≤
    (2 : ℝ) ^ (n - n / 2) *
      (18 * eps ^ 2 / n) ^ absoluteHalfExponent n
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Exact finite `O_eps(n^2)` form of `(absoluteballrate)`. -/
theorem log_absoluteHaarBallEnvelopeReal_le_three_sixteenths
    {n : ℕ} (hn : 4 ≤ n) {eps : ℝ} (heps : 0 < eps) :
    Real.log (absoluteHaarBallEnvelopeReal n eps) ≤
      -(3 / 16 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
        absoluteBallRemainder eps * (n : ℝ) ^ 2 := by
  let C : ℝ := 18 * eps ^ 2
  let e : ℝ := absoluteHalfExponent n
  let u : ℝ := (2 : ℝ) ^ (n - n / 2) * (C / n) ^ e
  have hn1 : 1 ≤ n := by omega
  have hnR : (0 : ℝ) < n := by positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hq : 0 < C / (n : ℝ) := div_pos hC hnR
  have he0 : 0 ≤ e := by
    dsimp [e]
    exact absoluteHalfExponent_nonneg (by omega)
  have hu : 0 < u := by
    dsimp [u]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos hq _)
  have henv : 0 < absoluteHaarBallEnvelopeReal n eps :=
    absoluteHaarBallEnvelopeReal_pos hn1 heps
  have hlogmin : Real.log (absoluteHaarBallEnvelopeReal n eps) ≤
      Real.log u := by
    apply Real.strictMonoOn_log.monotoneOn henv hu
    dsimp [absoluteHaarBallEnvelopeReal, u, C, e]
    exact min_le_right _ _
  have hlogu : Real.log u =
      ((n - n / 2 : ℕ) : ℝ) * Real.log 2 +
        e * (Real.log C - Real.log n) := by
    dsimp [u]
    rw [Real.log_mul (by positivity : (2 : ℝ) ^ (n - n / 2) ≠ 0)
      (Real.rpow_pos_of_pos hq e).ne', Real.log_pow,
      Real.log_rpow hq, Real.log_div hC.ne' hnR.ne']
  have hlogn0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn1)
  have hlogTwo0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hfirst : ((n - n / 2 : ℕ) : ℝ) * Real.log 2 ≤
      Real.log 2 * (n : ℝ) ^ 2 := by
    have hsub : ((n - n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.sub_le n (n / 2)
    have hnSq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      nlinarith
    calc
      ((n - n / 2 : ℕ) : ℝ) * Real.log 2 ≤
          (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hsub hlogTwo0
      _ ≤ Real.log 2 * (n : ℝ) ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hnSq hlogTwo0
  have heLower : (3 / 16 : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) / 2 ≤ e := by
    simpa only [e] using absoluteHalfExponent_lower (by omega : 2 ≤ n)
  have heUpper : e ≤ (n : ℝ) ^ 2 / 2 := by
    simpa only [e] using absoluteHalfExponent_upper (by omega : 2 ≤ n)
  have hmax0 : 0 ≤ max (Real.log C) 0 := le_max_right _ _
  have heC : e * Real.log C ≤
      ((n : ℝ) ^ 2 / 2) * max (Real.log C) 0 := by
    calc
      e * Real.log C ≤ e * max (Real.log C) 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) he0
      _ ≤ ((n : ℝ) ^ 2 / 2) * max (Real.log C) 0 :=
        mul_le_mul_of_nonneg_right heUpper hmax0
  have heLog : -(e * Real.log n) ≤
      -(((3 / 16 : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) / 2) *
        Real.log n) := by
    exact neg_le_neg (mul_le_mul_of_nonneg_right heLower hlogn0)
  have hlogSelf : Real.log (n : ℝ) ≤ (n : ℝ) :=
    Real.log_le_self (by positivity)
  have herr : (n : ℝ) / 2 * Real.log n ≤ (n : ℝ) ^ 2 / 2 := by
    nlinarith
  calc
    Real.log (absoluteHaarBallEnvelopeReal n eps) ≤ Real.log u := hlogmin
    _ = ((n - n / 2 : ℕ) : ℝ) * Real.log 2 +
        e * Real.log C - e * Real.log n := by rw [hlogu]; ring
    _ ≤ Real.log 2 * (n : ℝ) ^ 2 +
        ((n : ℝ) ^ 2 / 2) * max (Real.log C) 0 -
          (((3 / 16 : ℝ) * (n : ℝ) ^ 2 - (n : ℝ) / 2) *
            Real.log n) := by linarith
    _ ≤ -(3 / 16 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
        absoluteBallRemainder eps * (n : ℝ) ^ 2 := by
      dsimp [absoluteBallRemainder, C]
      nlinarith

/-! ## The `13/80` separation coefficient -/

/-- Exact finite `O_eps(n^2)` form of `(absoluteseparationrate)`, uniform
over every positive integer depth satisfying `m ≤ n / 100`. -/
theorem log_absoluteSeparationEnvelope_le_thirteen_eightieths
    {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (hdepth : 100 * m ≤ n)
    {eps : ℝ} (heps : 0 < eps) :
    Real.log ((absoluteCoverCard n m eps : ℝ) *
        absoluteHaarBallEnvelopeReal n eps) ≤
      -(13 / 80 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
        absoluteSeparationRemainder eps * (n : ℝ) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hmn : m ≤ n := by omega
  have hcardNat : 0 < absoluteCoverCard n m eps := by
    apply Nat.mul_pos
    · exact Nat.pow_pos (Nat.factorial_pos n)
    · exact Nat.pow_pos
        (coverGridSize_pos hm (absoluteDelta_pos (by omega) heps))
  have hcard : (0 : ℝ) < absoluteCoverCard n m eps := by
    exact_mod_cast hcardNat
  have henv : 0 < absoluteHaarBallEnvelopeReal n eps :=
    absoluteHaarBallEnvelopeReal_pos hn1 heps
  have hentropy := log_absoluteCoverCard_le_five_halves hn1 hm hmn heps
  have hball :=
    log_absoluteHaarBallEnvelopeReal_le_three_sixteenths hn heps
  have hlogn0 : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn1)
  have hdepthR : (100 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hdepth
  have hscale0 : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg (by positivity) hlogn0
  have hdepthLog := mul_le_mul_of_nonneg_right hdepthR hscale0
  have hleading :
      (5 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Real.log n ≤
        (1 / 40 : ℝ) * (n : ℝ) ^ 2 * Real.log n := by
    nlinarith [hdepthLog]
  have hC0 : 0 ≤ absoluteEntropyRemainder eps :=
    absoluteEntropyRemainder_nonneg heps
  have hdepthC := mul_le_mul_of_nonneg_left hdepthR
    (mul_nonneg hC0 (by positivity : (0 : ℝ) ≤ n))
  have hremainder :
      absoluteEntropyRemainder eps * (m : ℝ) * (n : ℝ) ≤
        (absoluteEntropyRemainder eps / 100) * (n : ℝ) ^ 2 := by
    nlinarith [hdepthC]
  rw [Real.log_mul hcard.ne' henv.ne']
  calc
    Real.log (absoluteCoverCard n m eps : ℝ) +
        Real.log (absoluteHaarBallEnvelopeReal n eps) ≤
      ((5 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Real.log n +
          absoluteEntropyRemainder eps * (m : ℝ) * (n : ℝ)) +
        (-(3 / 16 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
          absoluteBallRemainder eps * (n : ℝ) ^ 2) :=
      add_le_add hentropy hball
    _ ≤ -(13 / 80 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
        absoluteSeparationRemainder eps * (n : ℝ) ^ 2 := by
      dsimp [absoluteSeparationRemainder]
      nlinarith

/-- Exponential form of `(absolutelogentropy)`. -/
theorem absoluteCoverCard_le_exp_five_halves
    {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) (hmn : m ≤ n)
    {eps : ℝ} (heps : 0 < eps) :
    (absoluteCoverCard n m eps : ℝ≥0∞) ≤
      ENNReal.ofReal (Real.exp
        ((5 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Real.log n +
          absoluteEntropyRemainder eps * (m : ℝ) * (n : ℝ))) := by
  have hcardNat : 0 < absoluteCoverCard n m eps := by
    apply Nat.mul_pos
    · exact Nat.pow_pos (Nat.factorial_pos n)
    · exact Nat.pow_pos
        (coverGridSize_pos hm (absoluteDelta_pos (by omega) heps))
  have hcard : (0 : ℝ) < absoluteCoverCard n m eps := by
    exact_mod_cast hcardNat
  have hreal := (Real.log_le_iff_le_exp hcard).mp
    (log_absoluteCoverCard_le_five_halves hn hm hmn heps)
  calc
    (absoluteCoverCard n m eps : ℝ≥0∞) =
        ENNReal.ofReal (absoluteCoverCard n m eps : ℝ) := by norm_num
    _ ≤ ENNReal.ofReal (Real.exp
        ((5 / 2 : ℝ) * (m : ℝ) * (n : ℝ) * Real.log n +
          absoluteEntropyRemainder eps * (m : ℝ) * (n : ℝ))) :=
      ENNReal.ofReal_le_ofReal hreal

/-- Exponential form of `(absoluteballrate)`, now bounding the actual Haar
small-ball estimate used by `AbsoluteLower`. -/
theorem absolute_haarSmallBallBound_le_exp_three_sixteenths
    {n : ℕ} (hn : 4 ≤ n) {eps : ℝ} (heps : 0 < eps)
    (hlarge : 18 * eps ^ 2 ≤ (n : ℝ)) :
    haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      ENNReal.ofReal (Real.exp
        (-(3 / 16 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
          absoluteBallRemainder eps * (n : ℝ) ^ 2)) := by
  have henv := absoluteHaarBallEnvelopeReal_pos (by omega : 1 ≤ n) heps
  have hreal := (Real.log_le_iff_le_exp henv).mp
    (log_absoluteHaarBallEnvelopeReal_le_three_sixteenths hn heps)
  exact (absolute_haarSmallBallBound_le_envelope hn heps hlarge).trans
    (ENNReal.ofReal_le_ofReal hreal)

/-- Exponential form of `(absoluteseparationrate)` for the actual
cover-cardinality times Haar small-ball bound. -/
theorem absolute_cover_mul_smallBall_le_exp_thirteen_eightieths
    {n m : ℕ} (hn : 4 ≤ n) (hm : 0 < m) (hdepth : 100 * m ≤ n)
    {eps : ℝ} (heps : 0 < eps)
    (hlarge : 18 * eps ^ 2 ≤ (n : ℝ)) :
    (absoluteCoverCard n m eps : ℝ≥0∞) *
        haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      ENNReal.ofReal (Real.exp
        (-(13 / 80 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
          absoluteSeparationRemainder eps * (n : ℝ) ^ 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hcardNat : 0 < absoluteCoverCard n m eps := by
    apply Nat.mul_pos
    · exact Nat.pow_pos (Nat.factorial_pos n)
    · exact Nat.pow_pos
        (coverGridSize_pos hm (absoluteDelta_pos (by omega) heps))
  have hcard : (0 : ℝ) < absoluteCoverCard n m eps := by
    exact_mod_cast hcardNat
  have henv : 0 < absoluteHaarBallEnvelopeReal n eps :=
    absoluteHaarBallEnvelopeReal_pos hn1 heps
  have hproduct : 0 < (absoluteCoverCard n m eps : ℝ) *
      absoluteHaarBallEnvelopeReal n eps := mul_pos hcard henv
  have hreal := (Real.log_le_iff_le_exp hproduct).mp
    (log_absoluteSeparationEnvelope_le_thirteen_eightieths
      hn hm hdepth heps)
  calc
    (absoluteCoverCard n m eps : ℝ≥0∞) *
        haarSmallBallBound n (absoluteRadius n eps) (absoluteCap n eps) ≤
      (absoluteCoverCard n m eps : ℝ≥0∞) *
        ENNReal.ofReal (absoluteHaarBallEnvelopeReal n eps) :=
      mul_le_mul_of_nonneg_left
        (absolute_haarSmallBallBound_le_envelope hn heps hlarge) bot_le
    _ = ENNReal.ofReal ((absoluteCoverCard n m eps : ℝ) *
        absoluteHaarBallEnvelopeReal n eps) := by
      rw [show (absoluteCoverCard n m eps : ℝ≥0∞) =
        ENNReal.ofReal (absoluteCoverCard n m eps : ℝ) by norm_num]
      rw [← ENNReal.ofReal_mul (by positivity :
        0 ≤ (absoluteCoverCard n m eps : ℝ))]
    _ ≤ ENNReal.ofReal (Real.exp
        (-(13 / 80 : ℝ) * (n : ℝ) ^ 2 * Real.log n +
          absoluteSeparationRemainder eps * (n : ℝ) ^ 2)) :=
      ENNReal.ofReal_le_ofReal hreal

/-! ## Equivalent eventual leading-coefficient statements -/

/-- The entropy coefficient is eventually at most `5/2 + eta`, uniformly
for every `1 ≤ m ≤ n`. -/
theorem eventually_log_absoluteCoverCard_le_five_halves_add
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n →
      Real.log (absoluteCoverCard n m eps : ℝ) ≤
        ((5 / 2 : ℝ) + eta) * (m : ℝ) * (n : ℝ) * Real.log n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hthreshold := hlog.eventually_ge_atTop
    (absoluteEntropyRemainder eps / eta)
  have hone : ∀ᶠ n : ℕ in atTop, 1 ≤ n :=
    eventually_atTop.2 ⟨1, fun _ hn ↦ hn⟩
  filter_upwards [hthreshold, hone] with n hnlog hn
  intro m hm hmn
  have hC : absoluteEntropyRemainder eps ≤ eta * Real.log n := by
    have := (div_le_iff₀ heta).1 hnlog
    nlinarith
  have hmn0 : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
  have hrem := mul_le_mul_of_nonneg_right hC hmn0
  have hfinite := log_absoluteCoverCard_le_five_halves hn hm hmn heps
  nlinarith

/-- The shrinking-ball logarithmic coefficient is eventually at most
`-(3/16 - eta)`. -/
theorem eventually_log_absoluteHaarBallEnvelopeReal_le_three_sixteenths_sub
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (absoluteHaarBallEnvelopeReal n eps) ≤
        -((3 / 16 : ℝ) - eta) * (n : ℝ) ^ 2 * Real.log n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hthreshold := hlog.eventually_ge_atTop
    (absoluteBallRemainder eps / eta)
  have hfour : ∀ᶠ n : ℕ in atTop, 4 ≤ n :=
    eventually_atTop.2 ⟨4, fun _ hn ↦ hn⟩
  filter_upwards [hthreshold, hfour] with n hnlog hn
  have hD : absoluteBallRemainder eps ≤ eta * Real.log n := by
    have := (div_le_iff₀ heta).1 hnlog
    nlinarith
  have hnSq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hrem := mul_le_mul_of_nonneg_right hD hnSq
  exact (log_absoluteHaarBallEnvelopeReal_le_three_sixteenths hn heps).trans
    (by nlinarith)

/-- The combined separation coefficient is eventually at most
`-(13/80 - eta)`, simultaneously for every `m ≤ n / 100`. -/
theorem eventually_log_absoluteSeparationEnvelope_le_thirteen_eightieths_sub
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → 100 * m ≤ n →
      Real.log ((absoluteCoverCard n m eps : ℝ) *
          absoluteHaarBallEnvelopeReal n eps) ≤
        -((13 / 80 : ℝ) - eta) * (n : ℝ) ^ 2 * Real.log n := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hthreshold := hlog.eventually_ge_atTop
    (absoluteSeparationRemainder eps / eta)
  have hfour : ∀ᶠ n : ℕ in atTop, 4 ≤ n :=
    eventually_atTop.2 ⟨4, fun _ hn ↦ hn⟩
  filter_upwards [hthreshold, hfour] with n hnlog hn
  intro m hm hdepth
  have hE : absoluteSeparationRemainder eps ≤ eta * Real.log n := by
    have := (div_le_iff₀ heta).1 hnlog
    nlinarith
  have hnSq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hrem := mul_le_mul_of_nonneg_right hE hnSq
  exact
    (log_absoluteSeparationEnvelope_le_thirteen_eightieths
      hn hm hdepth heps).trans (by nlinarith)

end
end RotationMixing

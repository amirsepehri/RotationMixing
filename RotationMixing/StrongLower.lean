import RotationMixing.SharpSweepLipschitz
import RotationMixing.HaarColumnCap
import RotationMixing.NormalizedSeparation
import RotationMixing.PaperMetrics
import RotationMixing.TotalVariation

/-!
# The sublinear-depth obstruction

This file assembles the sharp support cover, the Haar small-ball estimate, and finite-net
separation into the asymptotic lower bound from the manuscript.  The sampler API uses `d`
adjacent rotations and hence matrices of order `d + 1`.

The sole geometric/probabilistic input left explicit is the one-step conditional Haar-column
cap estimate already isolated as `HasOneStepHaarColumnCapBound` in `HaarSmallBall`.
-/

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- The manuscript hypothesis `m_d = o((d+1) / log(d+1))`, stated using mathlib's exact
little-oh relation. -/
def SublinearLogDepth (m : ℕ → ℕ) : Prop :=
  (fun d : ℕ ↦ (m d : ℝ)) =o[atTop]
    (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ))

/-- The cardinality appearing in the sharp support cover at radius `delta`. -/
def strongLowerCoverCard (d m : ℕ) (delta : ℝ) : ℕ :=
  Nat.factorial (d + 1) ^ m * coverGridSize m delta ^ (m * d)

private theorem tendsto_matrixOrder_atTop :
    Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

/-- Little-oh depth is eventually no larger than the matrix order. -/
theorem SublinearLogDepth.eventually_le_matrixOrder {m : ℕ → ℕ}
    (hdepth : SublinearLogDepth m) :
    ∀ᶠ d in atTop, m d ≤ d + 1 := by
  have hsmall := hdepth.def (show (0 : ℝ) < 1 by norm_num)
  have hlog : ∀ᶠ d : ℕ in atTop,
      1 ≤ Real.log (((d + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp tendsto_matrixOrder_atTop).eventually_ge_atTop 1
  filter_upwards [hsmall, hlog] with d hm hlog
  have hN : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hlogpos : 0 < Real.log (((d + 1 : ℕ) : ℝ)) :=
    lt_of_lt_of_le zero_lt_one hlog
  have hmreal : (m d : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) / Real.log (((d + 1 : ℕ) : ℝ)) := by
    simp only [Real.norm_eq_abs] at hm
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m d),
      abs_of_pos (div_pos hN hlogpos)] at hm
    simpa using hm
  have hdiv : ((d + 1 : ℕ) : ℝ) /
      Real.log (((d + 1 : ℕ) : ℝ)) ≤ ((d + 1 : ℕ) : ℝ) := by
    apply (div_le_iff₀ hlogpos).2
    nlinarith
  exact_mod_cast hmreal.trans hdiv

/-- The exact cover cardinality is eventually bounded by a single power whose logarithm is
`3 m (d+1) log(d+1)`. -/
theorem strongLowerCoverCard_le_power_eventually {m : ℕ → ℕ}
    (hdepth : SublinearLogDepth m)
    {delta : ℝ} (_hdelta : 0 < delta) :
    ∀ᶠ d in atTop,
      strongLowerCoverCard d (m d) delta ≤
        (d + 1) ^ (3 * m d * (d + 1)) := by
  let K : ℕ := Nat.ceil (Real.pi * Real.sqrt 2 / delta) + 1
  have hKpos : 0 < K := by simp [K]
  have hKevent : ∀ᶠ d : ℕ in atTop, K ≤ d + 1 := by
    exact eventually_atTop.2 ⟨K, fun d hd ↦ by omega⟩
  filter_upwards [hdepth.eventually_le_matrixOrder, hKevent] with d hmle hKle
  let N := d + 1
  have hq : coverGridSize (m d) delta ≤ K * m d := by
    rw [coverGridSize, Nat.ceil_le]
    change Real.pi * Real.sqrt 2 * (m d : ℝ) / delta ≤ ((K * m d : ℕ) : ℝ)
    have hcK : Real.pi * Real.sqrt 2 / delta ≤ (K : ℝ) := by
      calc
        Real.pi * Real.sqrt 2 / delta ≤
            (Nat.ceil (Real.pi * Real.sqrt 2 / delta) : ℕ) := Nat.le_ceil _
        _ ≤ (K : ℕ) := by simp [K]
    push_cast
    rw [show Real.pi * Real.sqrt 2 * (m d : ℝ) / delta =
      (Real.pi * Real.sqrt 2 / delta) * (m d : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right hcK (by positivity)
  have hqN : coverGridSize (m d) delta ≤ N ^ 2 := by
    calc
      coverGridSize (m d) delta ≤ K * m d := hq
      _ ≤ N * N := Nat.mul_le_mul hKle hmle
      _ = N ^ 2 := by ring
  have hfac : Nat.factorial N ≤ N ^ N := Nat.factorial_le_pow N
  have hfirst : Nat.factorial N ^ m d ≤ (N ^ N) ^ m d :=
    Nat.pow_le_pow_left hfac _
  have hsecond : coverGridSize (m d) delta ^ (m d * d) ≤
      (N ^ 2) ^ (m d * d) := Nat.pow_le_pow_left hqN _
  have hexp : N * m d + 2 * (m d * d) ≤ 3 * m d * N := by
    dsimp [N]
    nlinarith
  calc
    strongLowerCoverCard d (m d) delta ≤
        (N ^ N) ^ m d * (N ^ 2) ^ (m d * d) :=
      Nat.mul_le_mul hfirst hsecond
    _ = N ^ (N * m d + 2 * (m d * d)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ N ^ (3 * m d * N) := Nat.pow_le_pow_right (by omega) hexp

/-- The logarithm of the cover cardinality is subquadratic under the little-oh depth
hypothesis, in the concrete upper-bound form needed below. -/
theorem strongLowerCoverCard_le_exp_quadratic_eventually {m : ℕ → ℕ}
    (hdepth : SublinearLogDepth m)
    {delta c : ℝ} (hdelta : 0 < delta) (hc : 0 < c) :
    ∀ᶠ d in atTop,
      (strongLowerCoverCard d (m d) delta : ℝ) ≤
        Real.exp (c * (((d + 1 : ℕ) : ℝ) ^ 2)) := by
  have hsmall := hdepth.def (show 0 < c / 3 by positivity)
  have hlog : ∀ᶠ d : ℕ in atTop,
      1 ≤ Real.log (((d + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp tendsto_matrixOrder_atTop).eventually_ge_atTop 1
  filter_upwards [strongLowerCoverCard_le_power_eventually hdepth hdelta,
      hsmall, hlog] with d hcard hm hlog
  let N : ℕ := d + 1
  have hNpos : (0 : ℝ) < N := by positivity
  have hlogpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog
  have hmreal : (m d : ℝ) ≤
      (c / 3) * ((N : ℝ) / Real.log (N : ℝ)) := by
    simp only [Real.norm_eq_abs] at hm
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m d)] at hm
    change (m d : ℝ) ≤ c / 3 *
      |(N : ℝ) / Real.log (N : ℝ)| at hm
    rw [abs_of_pos (div_pos hNpos hlogpos)] at hm
    simpa [N] using hm
  have hentropy : ((3 * m d * N : ℕ) : ℝ) * Real.log (N : ℝ) ≤
      c * (N : ℝ) ^ 2 := by
    push_cast
    change 3 * (m d : ℝ) * (N : ℝ) * Real.log (N : ℝ) ≤
      c * (N : ℝ) ^ 2
    calc
      3 * (m d : ℝ) * (N : ℝ) * Real.log (N : ℝ) =
          (m d : ℝ) * (3 * (N : ℝ) * Real.log (N : ℝ)) := by ring
      _ ≤ (c / 3 * ((N : ℝ) / Real.log (N : ℝ))) *
          (3 * (N : ℝ) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hmreal (by positivity)
      _ = c * (N : ℝ) ^ 2 := by
        field_simp
  calc
    (strongLowerCoverCard d (m d) delta : ℝ) ≤
        ((N ^ (3 * m d * N) : ℕ) : ℝ) := by exact_mod_cast hcard
    _ = ((N : ℝ) ^ (3 * m d * N)) := by norm_num
    _ = Real.exp (((3 * m d * N : ℕ) : ℝ) * Real.log (N : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hNpos]
    _ ≤ Real.exp (c * (N : ℝ) ^ 2) := Real.exp_le_exp.mpr hentropy

/-! ## A uniform quadratic-exponential form of the fixed-radius Haar ball bound -/

/-- The cap exponent in the fixed-radius Haar small-ball estimate is bounded below by a positive
quadratic once the trace threshold and cap threshold are fixed. -/
theorem haarSmallBall_exponent_lower_eventually {t a : ℝ}
    (hat : a < t) (ht1 : t < 1) (ha1 : a < 1) :
    ∀ᶠ n : ℕ in atTop,
      haarSmallBallSlope t a * (n : ℝ) ^ 2 / 8 ≤
        (haarSmallBallIndex n t a : ℝ) *
          (2 * (n : ℝ) - haarSmallBallIndex n t a - 1) / 4 := by
  have hspos : 0 < haarSmallBallSlope t a := by
    unfold haarSmallBallSlope
    exact div_pos (sub_pos.mpr hat) (sub_pos.mpr ha1)
  have hnlarge : ∀ᶠ n : ℕ in atTop,
      2 / haarSmallBallSlope t a ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hnpos : ∀ᶠ n : ℕ in atTop, 0 < n :=
    eventually_atTop.2 ⟨1, fun n hn ↦ by omega⟩
  filter_upwards [hnlarge, hnpos] with n hnlarge hnpos
  let s := haarSmallBallSlope t a
  let k := haarSmallBallIndex n t a
  have hsn : 2 ≤ s * (n : ℝ) := by
    have := (div_le_iff₀ hspos).mp hnlarge
    simpa [mul_comm, s] using this
  have hkfloor : s * (n : ℝ) < (k : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  have hkhalf : s * (n : ℝ) / 2 ≤ (k : ℝ) := by
    nlinarith
  have hklt : k < n := by
    exact haarSmallBallIndex_lt_dimension hnpos hat.le ht1 ha1
  have hsecond : (n : ℝ) ≤ 2 * (n : ℝ) - (k : ℝ) - 1 := by
    have hkreal : (k : ℝ) + 1 ≤ n := by exact_mod_cast hklt
    linarith
  have hmul : (s * (n : ℝ) / 2) * (n : ℝ) ≤
      (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) := by
    exact mul_le_mul hkhalf hsecond (by positivity) (by positivity)
  dsimp [s, k] at *
  nlinarith

/-- At every fixed normalized radius below `sqrt 2`, the explicit Haar small-ball bound is at
most `exp (-c n²)` for some `c > 0`, eventually in the matrix order. -/
theorem exists_haarSmallBallBound_le_exp_neg_sq {R a : ℝ}
    (hR0 : 0 < R) (_hRlt : R < Real.sqrt 2)
    (ha0 : 0 < a) (haR : a < 1 - R ^ 2 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      haarSmallBallBound n R a ≤
        ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) := by
  let t : ℝ := 1 - R ^ 2 / 2
  let s : ℝ := haarSmallBallSlope t a
  let b : ℝ := 1 - a ^ 2
  have hspos : 0 < s := by
    dsimp [s]
    unfold haarSmallBallSlope
    exact div_pos (sub_pos.mpr haR) (sub_pos.mpr (haR.trans (by
      nlinarith [sq_pos_of_pos hR0])))
  have ht1 : t < 1 := by
    dsimp [t]
    nlinarith [sq_pos_of_pos hR0]
  have ha1 : a < 1 := haR.trans ht1
  have hbpos : 0 < b := by
    dsimp [b]
    nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  have hb1 : b < 1 := by
    dsimp [b]
    nlinarith [sq_pos_of_pos ha0]
  have hlogb : Real.log b < 0 := Real.log_neg hbpos hb1
  let c : ℝ := -(s * Real.log b) / 16
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hspos hlogb)) (by norm_num)
  refine ⟨c, hc, ?_⟩
  have hexponent := haarSmallBall_exponent_lower_eventually haR ht1 ha1
  have habsorb : ∀ᶠ n : ℕ in atTop,
      Real.log 2 ≤ c * (n : ℝ) := by
    have hlarge : ∀ᶠ n : ℕ in atTop, Real.log 2 / c ≤ (n : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hlarge] with n hn
    exact (div_le_iff₀ hc).mp hn |>.trans_eq (mul_comm _ _)
  filter_upwards [hexponent, habsorb] with n hexp habsorb
  let k := haarSmallBallIndex n t a
  let e : ℝ := (k : ℝ) * (2 * (n : ℝ) - k - 1) / 4
  have he : s * (n : ℝ) ^ 2 / 8 ≤ e := by
    simpa [s, t, k, e] using hexp
  have hlogterm : Real.log b * e ≤ -2 * c * (n : ℝ) ^ 2 := by
    calc
      Real.log b * e ≤ Real.log b * (s * (n : ℝ) ^ 2 / 8) :=
        mul_le_mul_of_nonpos_left he hlogb.le
      _ = -2 * c * (n : ℝ) ^ 2 := by
        dsimp [c]
        ring
  have hnlog : (n : ℝ) * Real.log 2 ≤ c * (n : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_left habsorb (show (0 : ℝ) ≤ n by positivity)
    nlinarith
  have hpowtwo : (2 : ℝ) ^ (n - k) ≤
      Real.exp ((n : ℝ) * Real.log 2) := by
    calc
      (2 : ℝ) ^ (n - k) ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le n k)
      _ = Real.exp ((n : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hunion : haarTraceUnionBound n t a ≤
      Real.exp (-c * (n : ℝ) ^ 2) := by
    rw [haarTraceUnionBound]
    change (2 : ℝ) ^ (n - k) * b ^ e ≤ _
    rw [Real.rpow_def_of_pos hbpos]
    calc
      (2 : ℝ) ^ (n - k) * Real.exp (Real.log b * e) ≤
          Real.exp ((n : ℝ) * Real.log 2) * Real.exp (Real.log b * e) :=
        mul_le_mul_of_nonneg_right hpowtwo (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * Real.log 2 + Real.log b * e) :=
        (Real.exp_add _ _).symm
      _ ≤ Real.exp (-c * (n : ℝ) ^ 2) := by
        apply Real.exp_le_exp.mpr
        linarith
  calc
    haarSmallBallBound n R a ≤ ENNReal.ofReal (haarTraceUnionBound n t a) := by
      exact min_le_right _ _
    _ ≤ ENNReal.ofReal (Real.exp (-c * (n : ℝ) ^ 2)) :=
      ENNReal.ofReal_le_ofReal hunion

/-- The support-cover cardinality times the fixed-radius Haar small-ball bound tends to zero in
the sublinear-depth regime. -/
theorem tendsto_strongLower_cover_mul_smallBall_zero {m : ℕ → ℕ}
    (hdepth : SublinearLogDepth m) {R a delta : ℝ}
    (hdelta : 0 < delta) (hR0 : 0 < R) (hRlt : R < Real.sqrt 2)
    (ha0 : 0 < a) (haR : a < 1 - R ^ 2 / 2) :
    Tendsto (fun d : ℕ ↦
      (strongLowerCoverCard d (m d) delta : ℝ≥0∞) *
        haarSmallBallBound (d + 1) R a) atTop (nhds 0) := by
  obtain ⟨c, hc, hball⟩ :=
    exists_haarSmallBallBound_le_exp_neg_sq hR0 hRlt ha0 haR
  have hcover := strongLowerCoverCard_le_exp_quadratic_eventually hdepth hdelta
    (show 0 < c / 2 by positivity)
  have hball' : ∀ᶠ d : ℕ in atTop,
      haarSmallBallBound (d + 1) R a ≤
        ENNReal.ofReal (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2))) :=
    (tendsto_add_atTop_nat 1).eventually hball
  let upper : ℕ → ℝ≥0∞ := fun d ↦
    ENNReal.ofReal (Real.exp (-(c / 2) * (((d + 1 : ℕ) : ℝ) ^ 2)))
  have hprod : ∀ᶠ d : ℕ in atTop,
      (strongLowerCoverCard d (m d) delta : ℝ≥0∞) *
          haarSmallBallBound (d + 1) R a ≤ upper d := by
    filter_upwards [hcover, hball'] with d hcover hball
    have hcoverENN : (strongLowerCoverCard d (m d) delta : ℝ≥0∞) ≤
        ENNReal.ofReal
          (Real.exp ((c / 2) * (((d + 1 : ℕ) : ℝ) ^ 2))) := by
      simpa using ENNReal.ofReal_le_ofReal hcover
    calc
      (strongLowerCoverCard d (m d) delta : ℝ≥0∞) *
          haarSmallBallBound (d + 1) R a ≤
          ENNReal.ofReal
              (Real.exp ((c / 2) * (((d + 1 : ℕ) : ℝ) ^ 2))) *
            ENNReal.ofReal
              (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2))) :=
        mul_le_mul hcoverENN hball bot_le bot_le
      _ = upper d := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
  have horderSq : Tendsto
      (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) ^ 2)) atTop atTop :=
    by simpa only [pow_two] using
      tendsto_matrixOrder_atTop.atTop_mul_atTop₀ tendsto_matrixOrder_atTop
  have hexponent : Tendsto
      (fun d : ℕ ↦ -(c / 2) * (((d + 1 : ℕ) : ℝ) ^ 2)) atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp horderSq
    have hscaled := hneg.const_mul_atBot (show 0 < c / 2 by positivity)
    simpa only [Function.comp_apply, mul_neg, neg_mul] using hscaled
  have hupper : Tendsto upper atTop (nhds 0) := by
    simpa [upper, Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hexponent)
  rw [tendsto_order]
  constructor
  · intro q hq
    exact (not_lt_of_ge bot_le hq).elim
  · intro q hq
    have huq := hupper.eventually_lt_const hq
    filter_upwards [hprod, huq] with d hd hu
    exact hd.trans_lt hu

/-! ## The fixed-radius separation witness -/

/-- The only input to the strong lower bound not proved in this file: the uniform one-step
Haar column-cap estimate in every nontrivial matrix dimension.  It is bundled here so that
the final asymptotic theorem has exactly one explicit geometric hypothesis. -/
def HasStrongLowerHaarColumnCapBounds : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (a : ℝ), 0 < a → a < 1 →
    HasOneStepHaarColumnCapBound
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) a

/-- Normalized Haar measure supplies the column-cap input in every matrix order used by the
sampler. -/
theorem orthogonalHaar_hasStrongLowerHaarColumnCapBounds :
    HasStrongLowerHaarColumnCapBounds := by
  intro d _hd a ha0 ha1
  exact orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1

/-- Half the gap between a test radius `r` and the typical radius `sqrt 2`. -/
noncomputable def strongLowerDelta (r : ℝ) : ℝ := (Real.sqrt 2 - r) / 2

/-- The Haar-ball radius used for the test radius `r`. -/
noncomputable def strongLowerRadius (r : ℝ) : ℝ := r + strongLowerDelta r

/-- A canonical cap threshold strictly between zero and the trace threshold. -/
noncomputable def strongLowerCap (r : ℝ) : ℝ :=
  (1 - strongLowerRadius r ^ 2 / 2) / 2

theorem strongLowerDelta_pos {r : ℝ} (hr : r < Real.sqrt 2) :
    0 < strongLowerDelta r := by
  simp only [strongLowerDelta]
  linarith

theorem strongLowerRadius_eq (r : ℝ) :
    strongLowerRadius r = (r + Real.sqrt 2) / 2 := by
  simp only [strongLowerRadius, strongLowerDelta]
  ring

theorem strongLowerRadius_sub_delta (r : ℝ) :
    strongLowerRadius r - strongLowerDelta r = r := by
  simp only [strongLowerRadius]
  ring

theorem strongLowerRadius_pos {r : ℝ} (hr0 : 0 < r) :
    0 < strongLowerRadius r := by
  rw [strongLowerRadius_eq]
  positivity

theorem strongLowerRadius_lt_sqrt_two {r : ℝ} (hr : r < Real.sqrt 2) :
    strongLowerRadius r < Real.sqrt 2 := by
  rw [strongLowerRadius_eq]
  linarith

theorem strongLowerCap_pos {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    0 < strongLowerCap r := by
  have hR0 := strongLowerRadius_pos hr0
  have hRlt := strongLowerRadius_lt_sqrt_two hr
  have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : strongLowerRadius r ^ 2 < 2 := by
    nlinarith [sq_lt_sq₀ hR0.le (Real.sqrt_nonneg 2) |>.2 hRlt]
  simp only [strongLowerCap]
  linarith

theorem strongLowerCap_lt_traceThreshold {r : ℝ} (hr0 : 0 < r)
    (hr : r < Real.sqrt 2) :
    strongLowerCap r < 1 - strongLowerRadius r ^ 2 / 2 := by
  have hcap := strongLowerCap_pos hr0 hr
  simp only [strongLowerCap] at hcap ⊢
  linarith

theorem strongLowerCap_lt_one {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    strongLowerCap r < 1 := by
  exact (strongLowerCap_lt_traceThreshold hr0 hr).trans (by
    nlinarith [sq_pos_of_pos (strongLowerRadius_pos hr0)])

/-- Cover-cardinality times Haar-ball mass for the canonical parameters attached to `r`. -/
noncomputable def strongLowerError (m : ℕ → ℕ) (r : ℝ) (d : ℕ) : ℝ≥0∞ :=
  (strongLowerCoverCard d (m d) (strongLowerDelta r) : ℝ≥0∞) *
    haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r)

/-- The lower-bound witness obtained from support separation at a fixed test radius. -/
noncomputable def strongLowerWitness (m : ℕ → ℕ) (r : ℝ) (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal r * (1 - min 1 (strongLowerError m r d))

/-- Cancelling the ambient Frobenius `sqrt n` converts normalized separation back to its stated
normalized radius. -/
theorem normalized_scale_cancel {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r)
    (q : ℝ≥0∞) :
    (ENNReal.ofReal (r * Real.sqrt n) * q) /
        ENNReal.ofReal (Real.sqrt n) = ENNReal.ofReal r * q := by
  rw [ENNReal.ofReal_mul hr]
  rw [show ENNReal.ofReal r * ENNReal.ofReal (Real.sqrt n) * q =
      (ENNReal.ofReal r * q) * ENNReal.ofReal (Real.sqrt n) by ac_rfl]
  exact ENNReal.mul_div_cancel_right (by positivity) (by simp)

theorem tendsto_strongLowerError_zero {m : ℕ → ℕ}
    (hdepth : SublinearLogDepth m) {r : ℝ} (hr0 : 0 < r)
    (hr : r < Real.sqrt 2) :
    Tendsto (strongLowerError m r) atTop (nhds 0) := by
  exact tendsto_strongLower_cover_mul_smallBall_zero hdepth
    (strongLowerDelta_pos hr) (strongLowerRadius_pos hr0)
    (strongLowerRadius_lt_sqrt_two hr) (strongLowerCap_pos hr0 hr)
    (strongLowerCap_lt_traceThreshold hr0 hr)

/-- At a fixed `r < sqrt 2`, the separation witness tends to `r`. -/
theorem tendsto_strongLowerWitness {m : ℕ → ℕ}
    (hdepth : SublinearLogDepth m) {r : ℝ} (hr0 : 0 < r)
    (hr : r < Real.sqrt 2) :
    Tendsto (strongLowerWitness m r) atTop (nhds (ENNReal.ofReal r)) := by
  have herr := tendsto_strongLowerError_zero hdepth hr0 hr
  have hmin : Tendsto (fun d ↦ min 1 (strongLowerError m r d)) atTop (nhds 0) := by
    simpa using tendsto_const_nhds.min herr
  have hpair : Tendsto (fun d ↦ (1, min 1 (strongLowerError m r d))) atTop
      (nhds ((1, 0) : ℝ≥0∞ × ℝ≥0∞)) :=
    by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk hmin
  have hsub : Tendsto (fun d ↦ 1 - min 1 (strongLowerError m r d)) atTop
      (nhds (1 : ℝ≥0∞)) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_sub (a := (1 : ℝ≥0∞)) (b := 0)
      (Or.inl (by simp))).comp hpair
  have hmulPair : Tendsto
      (fun d ↦ (ENNReal.ofReal r, 1 - min 1 (strongLowerError m r d))) atTop
      (nhds ((ENNReal.ofReal r, 1) : ℝ≥0∞ × ℝ≥0∞)) := by
    rw [nhds_prod_eq]
    exact tendsto_const_nhds.prodMk hsub
  change Tendsto (fun d ↦
    ENNReal.ofReal r * (1 - min 1 (strongLowerError m r d))) atTop
      (nhds (ENNReal.ofReal r))
  simpa [Function.comp_def] using
    (ENNReal.tendsto_mul (a := ENNReal.ofReal r) (b := 1)
      (Or.inr (by simp)) (Or.inl (by simp))).comp hmulPair

/-- The fixed-radius witness is eventually below normalized `W₁`, uniformly over all
deterministic insertions and starting matrices. -/
theorem strongLowerWitness_le_wasserstein_one_eventually
    {m : ℕ → ℕ} (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1))
    (hcolumn : HasStrongLowerHaarColumnCapBounds)
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ∀ᶠ d : ℕ in atTop,
      strongLowerWitness m r d ≤
        normalizedWasserstein 1 (d + 1) (processLaw d (m d) (A d) (x d))
          (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hdpos] with d hd
  let delta := strongLowerDelta r
  let R := strongLowerRadius r
  let a := strongLowerCap r
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_processSupport_cover_sharp hd (hmpos d) (strongLowerDelta_pos hr) (A d) (x d)
  have hR0 : 0 < R := strongLowerRadius_pos hr0
  have hRlt : R < Real.sqrt 2 := strongLowerRadius_lt_sqrt_two hr
  have ha0 : 0 < a := strongLowerCap_pos hr0 hr
  have haR : a < 1 - R ^ 2 / 2 := strongLowerCap_lt_traceThreshold hr0 hr
  have ha1 : a < 1 := strongLowerCap_lt_one hr0 hr
  let B := haarSmallBallBound (d + 1) R a
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent z R) ≤ B := by
    intro z _hz
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound (by omega)
      hR0 hRlt ha0 haR (hcolumn d hd a ha0 ha1) z
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := processLaw d (m d) (A d) (x d))
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_samplerRange d (m d) (A d) (x d))
    (processLaw_samplerRange_eq_one d (m d) (A d) (x d))
    (strongLowerDelta_pos hr).le
    (show delta < R by
      dsimp [delta, R]
      rw [strongLowerRadius, add_comm]
      linarith)
    (by simpa [samplerRange, processSupport, delta] using hnet)
    hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1) (processLaw d (m d) (A d) (x d))
          (haarProbability (OrthogonalMatrix (d + 1))) := by
    rw [show R - strongLowerDelta r = r by
      dsimp [R]
      exact strongLowerRadius_sub_delta r] at hsep
    rw [normalized_scale_cancel (by omega) hr0.le] at hsep
    simpa using hsep
  have hcard : Z.card ≤ strongLowerCoverCard d (m d) delta := by
    simpa [strongLowerCoverCard, delta] using hZcard
  have hprod : (Z.card : ℝ≥0∞) * B ≤ strongLowerError m r d := by
    dsimp [strongLowerError, B, R, a, delta]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) bot_le
  have hmin : min 1 ((Z.card : ℝ≥0∞) * B) ≤
      min 1 (strongLowerError m r d) := min_le_min_left 1 hprod
  exact (mul_le_mul_of_nonneg_left (tsub_le_tsub_left hmin 1) bot_le).trans hsep'

/-! ## The asymptotic obstruction -/

/-- Monotonicity from normalized `W₁` to normalized `W₂`. -/
theorem normalizedWasserstein_one_le_two {n : ℕ}
    (μ ν : ProbabilityMeasure (OrthogonalMatrix n)) :
    normalizedWasserstein 1 n μ ν ≤ normalizedWasserstein 2 n μ ν := by
  unfold normalizedWasserstein frobeniusWasserstein
  apply ENNReal.div_le_div_right
  -- `OrthogonalMatrix` inherits the ambient Frobenius `PseudoEMetricSpace`; spelling out its
  -- induced topology avoids the harmless metric/subtype instance diamond here.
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

/-- Under sublinear logarithmic depth, normalized `W₁` from the sampler law to Haar tends
to the maximal independent-coupling scale `sqrt 2`, uniformly in the sense that the insertion
and starting matrices may be arbitrary dimension-indexed sequences. -/
theorem strongLower_wasserstein_one_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1) (processLaw d (m d) (A d) (x d))
        (haarProbability (OrthogonalMatrix (d + 1)))) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hqtop : q ≠ ∞ := ne_top_of_lt hq
    have htargetTop : ENNReal.ofReal (Real.sqrt 2) ≠ ∞ := ENNReal.ofReal_ne_top
    have hqreal : q.toReal < Real.sqrt 2 := by
      rw [← ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]
      exact (ENNReal.toReal_lt_toReal hqtop htargetTop).2 hq
    let r : ℝ := (q.toReal + Real.sqrt 2) / 2
    have hr0 : 0 < r := by
      dsimp [r]
      have hsqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
      nlinarith [ENNReal.toReal_nonneg (a := q)]
    have hr : r < Real.sqrt 2 := by
      dsimp [r]
      linarith
    have hqr : q < ENNReal.ofReal r := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hqtop]
      dsimp [r]
      linarith
    have hwitness := tendsto_strongLowerWitness hdepth hr0 hr
    have hqlower := hwitness.eventually_const_lt hqr
    have hsep := strongLowerWitness_le_wasserstein_one_eventually
      hmpos A x orthogonalHaar_hasStrongLowerHaarColumnCapBounds hr0 hr
    filter_upwards [hqlower, hsep] with d hd hle
    exact hd.trans_le hle
  · intro q hq
    have hupper : ∀ d : ℕ,
        normalizedWasserstein 1 (d + 1) (processLaw d (m d) (A d) (x d))
            (haarProbability (OrthogonalMatrix (d + 1))) ≤
          ENNReal.ofReal (Real.sqrt 2) := by
      intro d
      exact (normalizedWasserstein_one_le_two _ _).trans
        (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two (by omega) _)
    filter_upwards [] with d
    exact (hupper d).trans_lt hq

/-- The corresponding normalized `W₂` convergence. -/
theorem strongLower_wasserstein_two_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1) (processLaw d (m d) (A d) (x d))
        (haarProbability (OrthogonalMatrix (d + 1)))) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hW1 := strongLower_wasserstein_one_tendsto hdepth hmpos A x
    have hqW1 := hW1.eventually_const_lt hq
    filter_upwards [hqW1] with d hd
    exact hd.trans_le (normalizedWasserstein_one_le_two _ _)
  · intro q hq
    filter_upwards [] with d
    exact (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two (by omega)
      (processLaw d (m d) (A d) (x d))).trans_lt hq

/-- The manuscript's sublinear-depth obstruction, with matrix order `d + 1`: any positive
depth sequence `m` satisfying `m d = o((d+1)/log(d+1))` stays asymptotically at normalized
`W₁`- and `W₂`-distance `sqrt 2` from Haar, for arbitrary deterministic insertions and
starts. -/
theorem sublinearDepth_obstruction
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1) (processLaw d (m d) (A d) (x d))
        (haarProbability (OrthogonalMatrix (d + 1)))) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) ∧
      Tendsto (fun d : ℕ ↦
        normalizedWasserstein 2 (d + 1) (processLaw d (m d) (A d) (x d))
          (haarProbability (OrthogonalMatrix (d + 1)))) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) :=
  ⟨strongLower_wasserstein_one_tendsto hdepth hmpos A x,
    strongLower_wasserstein_two_tendsto hdepth hmpos A x⟩

end

end RotationMixing

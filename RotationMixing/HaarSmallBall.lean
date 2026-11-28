import RotationMixing.Haar
import RotationMixing.MatrixGeometry
import RotationMixing.SphereCap

/-!
# Haar small-ball estimates

This file formalizes the deterministic and finite-union parts of the Haar small-ball
lemma.  It isolates one probabilistic input, `HasHaarColumnCapBound`: the result of
successively conditioning Haar-distributed orthogonal matrices on their preceding
columns and applying the spherical-cap estimate.

Mathlib has regular conditional distributions, Haar measures, and surface measure on
spheres, but no theorem identifying the conditional law of an orthogonal-matrix column
with normalized surface measure on the sphere in the preceding columns' orthogonal
complement.  The final theorem therefore takes that statement's iterated consequence
as an explicit hypothesis.  No axiom is introduced: all trace, counting, union-bound,
center-reduction, and exponent calculations downstream of it are proved here.
-/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

section Parameters

/-- The fraction of diagonal entries forced above `a` by a normalized trace lower bound `t`. -/
noncomputable def haarSmallBallSlope (t a : ℝ) : ℝ :=
  (t - a) / (1 - a)

/-- The integer number of diagonal entries used in the union bound. -/
noncomputable def haarSmallBallIndex (n : ℕ) (t a : ℝ) : ℕ :=
  ⌊haarSmallBallSlope t a * n⌋₊

/-- Sum of the spherical-cap exponents encountered in `k` successive columns. -/
noncomputable def sequentialCapExponent (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, ((n : ℝ) - (j : ℝ) - 1) / 2

/-- Closed form for the sum of the successive spherical-cap exponents. -/
theorem sequentialCapExponent_eq (n k : ℕ) :
    sequentialCapExponent n k =
      (k : ℝ) * (2 * (n : ℝ) - k - 1) / 4 := by
  induction k with
  | zero => simp [sequentialCapExponent]
  | succ k ih =>
    rw [sequentialCapExponent, Finset.sum_range_succ]
    rw [show (∑ x ∈ Finset.range k, ((n : ℝ) - (x : ℝ) - 1) / 2) =
        sequentialCapExponent n k from rfl]
    rw [ih]
    push_cast
    ring

theorem haarSmallBallSlope_nonneg {t a : ℝ} (hat : a ≤ t) (ha1 : a ≤ 1) :
    0 ≤ haarSmallBallSlope t a := by
  exact div_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr ha1)

theorem haarSmallBallSlope_lt_one {t a : ℝ} (ht1 : t < 1) (ha1 : a < 1) :
    haarSmallBallSlope t a < 1 := by
  unfold haarSmallBallSlope
  exact (div_lt_one (sub_pos.mpr ha1)).2 (by linarith)

theorem haarSmallBallIndex_lt_dimension {n : ℕ} (hn : 0 < n) {t a : ℝ}
    (hat : a ≤ t) (ht1 : t < 1) (ha1 : a < 1) :
    haarSmallBallIndex n t a < n := by
  apply (Nat.floor_lt
    (mul_nonneg (haarSmallBallSlope_nonneg hat ha1.le) (by positivity))).2
  have hnR : (0 : ℝ) < n := by positivity
  have hs := haarSmallBallSlope_lt_one ht1 ha1
  nlinarith

/-- The untruncated expression in the Haar small-ball bound. -/
noncomputable def haarTraceUnionBound (n : ℕ) (t a : ℝ) : ℝ :=
  let k := haarSmallBallIndex n t a
  2 ^ (n - k) *
    (1 - a ^ 2) ^ ((k : ℝ) * (2 * (n : ℝ) - k - 1) / 4)

/-- The probability bound, truncated at one. -/
noncomputable def haarTraceSmallBallBound (n : ℕ) (t a : ℝ) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal (haarTraceUnionBound n t a))

/-- The manuscript's bound with `t = 1 - R² / 2`. -/
noncomputable def haarSmallBallBound (n : ℕ) (R a : ℝ) : ℝ≥0∞ :=
  haarTraceSmallBallBound n (1 - R ^ 2 / 2) a

end Parameters

section DeterministicTrace

/-- Indices whose diagonal entry is at least `a`. -/
noncomputable def largeDiagonalIndices {n : ℕ} (U : OrthogonalMatrix n) (a : ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ a ≤ U.1 i i

private theorem sum_diagonal_majorants {n : ℕ} (U : OrthogonalMatrix n) (a : ℝ) :
    (∑ i : Fin n, if a ≤ U.1 i i then (1 : ℝ) else a) =
      (largeDiagonalIndices U a).card +
        (n - (largeDiagonalIndices U a).card : ℕ) * a := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcard := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i ↦ a ≤ U.1 i i)
  have hcomp :
      (Finset.univ.filter fun i : Fin n ↦ ¬a ≤ U.1 i i).card =
        n - (largeDiagonalIndices U a).card := by
    simp only [largeDiagonalIndices]
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  rw [hcomp]
  simp [largeDiagonalIndices]

/-- Every diagonal entry of an orthogonal matrix is at most one, giving the trace majorant
used in the counting argument. -/
theorem trace_le_card_largeDiagonalIndices {n : ℕ} (U : OrthogonalMatrix n) (a : ℝ) :
    Matrix.trace U.1 ≤
      (largeDiagonalIndices U a).card +
        (n - (largeDiagonalIndices U a).card : ℕ) * a := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  calc
    (∑ i : Fin n, U.1 i i) ≤
        ∑ i : Fin n, if a ≤ U.1 i i then (1 : ℝ) else a := by
      apply Finset.sum_le_sum
      intro i hi
      split_ifs with h
      · have hentry := entry_norm_bound_of_unitary U.2 i i
        rw [Real.norm_eq_abs] at hentry
        exact (le_abs_self _).trans hentry
      · exact le_of_not_ge h
    _ = _ := sum_diagonal_majorants U a

/-- A trace lower bound forces at least `floor(s n)` diagonal entries to exceed `a`. -/
theorem haarSmallBallIndex_le_card_largeDiagonalIndices {n : ℕ}
    (U : OrthogonalMatrix n) {t a : ℝ} (ha1 : a < 1)
    (htrace : t * n ≤ Matrix.trace U.1) :
    haarSmallBallIndex n t a ≤ (largeDiagonalIndices U a).card := by
  have hcard : (largeDiagonalIndices U a).card ≤ n := by
    simpa [largeDiagonalIndices] using Finset.card_le_card
      (Finset.filter_subset (fun i : Fin n ↦ a ≤ U.1 i i) Finset.univ)
  have hu := htrace.trans (trace_le_card_largeDiagonalIndices U a)
  rw [Nat.cast_sub hcard] at hu
  apply Nat.floor_le_of_le
  unfold haarSmallBallSlope
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (sub_pos.mpr ha1)).2
  nlinarith

/-- Frobenius distance to the identity expressed through the trace. -/
theorem frobeniusSq_sub_one {n : ℕ} (U : OrthogonalMatrix n) :
    frobeniusSq (U.1 - 1) = 2 * (n : ℝ) - 2 * Matrix.trace U.1 := by
  rw [frobeniusSq, Matrix.transpose_sub]
  simp only [Matrix.transpose_one, sub_mul, mul_sub, one_mul, mul_one]
  rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2]
  simp only [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_transpose, Fintype.card_fin]
  ring

/-- Exact normalized-distance/trace identity at the identity matrix. -/
theorem normalizedDistance_one_sq {n : ℕ} (hn : 0 < n) (U : OrthogonalMatrix n) :
    normalizedDistance U 1 ^ 2 = 2 - 2 * Matrix.trace U.1 / n := by
  rw [normalizedDistance, frobeniusDistance, div_pow, frobenius_norm_sq]
  change frobeniusSq (U.1 - 1) / Real.sqrt (n : ℝ) ^ 2 = _
  rw [frobeniusSq_sub_one, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
  field_simp

/-- Membership in a normalized ball about the identity implies the trace threshold used
in the manuscript. -/
theorem trace_ge_of_normalizedDistance_one_le {n : ℕ} (hn : 0 < n)
    (U : OrthogonalMatrix n) {R : ℝ} (hball : normalizedDistance U 1 ≤ R) :
    (1 - R ^ 2 / 2) * n ≤ Matrix.trace U.1 := by
  have hsquare : normalizedDistance U 1 ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (normalizedDistance_nonneg U 1) hball 2
  rw [normalizedDistance_one_sq hn] at hsquare
  have hnR : (0 : ℝ) < n := by positivity
  rw [show 2 * Matrix.trace U.1 / (n : ℝ) =
      2 * (Matrix.trace U.1 / n) by ring] at hsquare
  have hfrac : 1 - R ^ 2 / 2 ≤ Matrix.trace U.1 / n := by
    linarith
  exact (le_div_iff₀ hnR).mp hfrac

end DeterministicTrace

section ColumnInput

/-- The event that all diagonal entries indexed by `S` are at least `a`. -/
def diagonalCapEvent {n : ℕ} (S : Finset (Fin n)) (a : ℝ) :
    Set (OrthogonalMatrix n) :=
  {U | ∀ i ∈ S, a ≤ U.1 i i}

theorem measurableSet_diagonalCapEvent {n : ℕ} (S : Finset (Fin n)) (a : ℝ) :
    MeasurableSet (diagonalCapEvent S a) := by
  classical
  rw [show diagonalCapEvent S a =
      ⋂ i ∈ (S : Set (Fin n)), {U : OrthogonalMatrix n | a ≤ U.1 i i} by
    ext U
    simp [diagonalCapEvent]]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ S
  · have hi' : i ∈ (S : Set (Fin n)) := by simpa
    simp only [hi', iInter_true]
    change MeasurableSet ((fun U : OrthogonalMatrix n ↦ U.1 i i) ⁻¹' Ici a)
    have hcont : Continuous (fun U : OrthogonalMatrix n ↦ U.1 i i) :=
      (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)
    exact measurableSet_Ici.preimage hcont.measurable
  · have hi' : i ∉ (S : Set (Fin n)) := by simpa
    simp [hi']

/-- The one-column factor supplied by the spherical-cap estimate after `r` columns
have already been exposed. -/
noncomputable def oneColumnCapFactor (n r : ℕ) (a : ℝ) : ℝ :=
  (1 / 2) * (1 - a ^ 2) ^ (((n : ℝ) - r - 1) / 2)

/-- Product of the first `k` one-column cap factors. -/
noncomputable def diagonalCapProduct (n k : ℕ) (a : ℝ) : ℝ :=
  (1 / 2) ^ k * (1 - a ^ 2) ^ sequentialCapExponent n k

theorem sequentialCapExponent_succ (n k : ℕ) :
    sequentialCapExponent n (k + 1) =
      sequentialCapExponent n k + ((n : ℝ) - k - 1) / 2 := by
  rw [sequentialCapExponent, Finset.sum_range_succ]
  rfl

theorem oneColumnCapFactor_nonneg (n r : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    0 ≤ oneColumnCapFactor n r a := by
  have hq : 0 ≤ 1 - a ^ 2 := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  exact mul_nonneg (by norm_num) (Real.rpow_nonneg hq _)

theorem oneColumnCapFactor_mul_diagonalCapProduct (n k : ℕ) {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) :
    oneColumnCapFactor n k a * diagonalCapProduct n k a =
      diagonalCapProduct n (k + 1) a := by
  have hq : 0 < 1 - a ^ 2 := by
    nlinarith [sq_nonneg (a - 1), sq_nonneg a]
  rw [oneColumnCapFactor, diagonalCapProduct, diagonalCapProduct,
    sequentialCapExponent_succ, Real.rpow_add hq, pow_succ]
  ring

/-- Explicit hypothesis representing the unavailable Haar disintegration bridge.

For every set `S` of previously selected diagonal constraints, adjoining one more
constraint costs at most the spherical-cap factor for a sphere of dimension
`n - |S|`.  This is precisely what the conditional uniform-column description of
Haar measure supplies.
-/
def HasOneStepHaarColumnCapBound {n : ℕ}
    (μ : Measure (OrthogonalMatrix n)) (a : ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (i : Fin n), i ∉ S →
    μ (diagonalCapEvent (insert i S) a) ≤
      ENNReal.ofReal (oneColumnCapFactor n S.card a) * μ (diagonalCapEvent S a)

/-- The iterated consequence of the conditional Haar-column cap bound. -/
def HasHaarColumnCapBound {n : ℕ}
    (μ : Measure (OrthogonalMatrix n)) (a : ℝ) : Prop :=
  ∀ S : Finset (Fin n),
    μ (diagonalCapEvent S a) ≤ ENNReal.ofReal (diagonalCapProduct n S.card a)

/-- Iterating the one-column conditional estimate gives the full product bound. -/
theorem hasHaarColumnCapBound_of_oneStep {n : ℕ}
    (μ : Measure (OrthogonalMatrix n)) [IsProbabilityMeasure μ]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hstep : HasOneStepHaarColumnCapBound μ a) :
    HasHaarColumnCapBound μ a := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      simp [diagonalCapEvent, diagonalCapProduct, sequentialCapExponent]
  | @insert i S hi ih =>
      calc
        μ (diagonalCapEvent (insert i S) a) ≤
            ENNReal.ofReal (oneColumnCapFactor n S.card a) *
              μ (diagonalCapEvent S a) :=
          hstep S i hi
        _ ≤ ENNReal.ofReal (oneColumnCapFactor n S.card a) *
              ENNReal.ofReal (diagonalCapProduct n S.card a) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ENNReal.ofReal (diagonalCapProduct n (insert i S).card a) := by
          rw [← ENNReal.ofReal_mul (oneColumnCapFactor_nonneg n S.card ha0 ha1)]
          rw [Finset.card_insert_of_notMem hi]
          congr 1
          exact oneColumnCapFactor_mul_diagonalCapProduct n S.card ha0 ha1

end ColumnInput

section UnionBound

/-- Orthogonal matrices whose normalized trace is at least `t`. -/
def traceThresholdEvent (n : ℕ) (t : ℝ) : Set (OrthogonalMatrix n) :=
  {U | t * n ≤ Matrix.trace U.1}

theorem measurableSet_traceThresholdEvent (n : ℕ) (t : ℝ) :
    MeasurableSet (traceThresholdEvent n t) := by
  unfold traceThresholdEvent
  change MeasurableSet
    ((fun U : OrthogonalMatrix n ↦ Matrix.trace U.1) ⁻¹' Ici (t * n))
  have hcont : Continuous (fun U : OrthogonalMatrix n ↦ Matrix.trace U.1) := by
    unfold Matrix.trace Matrix.diag
    apply continuous_finsetSum
    intro i hi
    exact (continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val)
  exact measurableSet_Ici.preimage hcont.measurable

/-- The trace event is covered by the union over all `k`-subsets of diagonal cap events. -/
theorem traceThresholdEvent_subset_iUnion_diagonalCapEvent {n : ℕ} {t a : ℝ}
    (ha1 : a < 1) :
    traceThresholdEvent n t ⊆
      ⋃ S ∈ Finset.powersetCard (haarSmallBallIndex n t a) Finset.univ,
        diagonalCapEvent S a := by
  intro U hU
  have hkcard := haarSmallBallIndex_le_card_largeDiagonalIndices U ha1 hU
  obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hkcard
  have hSP : S ∈ Finset.powersetCard (haarSmallBallIndex n t a)
      (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩
  apply Set.mem_iUnion_of_mem S
  apply Set.mem_iUnion_of_mem hSP
  intro i hi
  have hiJ := hSJ hi
  simpa [largeDiagonalIndices] using hiJ

/-- The elementary cancellation `2ⁿ · 2⁻ᵏ = 2ⁿ⁻ᵏ`, together with the closed
form for the cap exponent. -/
theorem two_pow_mul_diagonalCapProduct {n k : ℕ} (hk : k ≤ n) (a : ℝ) :
    (2 ^ n : ℝ≥0∞) * ENNReal.ofReal (diagonalCapProduct n k a) =
      ENNReal.ofReal
        ((2 : ℝ) ^ (n - k) *
          (1 - a ^ 2) ^ ((k : ℝ) * (2 * (n : ℝ) - k - 1) / 4)) := by
  rw [diagonalCapProduct, sequentialCapExponent_eq]
  have htwo : (2 ^ n : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by norm_num
  rw [htwo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  congr 1
  rw [← mul_assoc]
  congr 1
  rw [div_pow, one_pow, one_div]
  exact (pow_sub₀ (2 : ℝ) (by norm_num) hk).symm

/-- Complete finite union bound downstream of the Haar-column input. -/
theorem measure_traceThresholdEvent_le_unionBound {n : ℕ}
    (μ : Measure (OrthogonalMatrix n)) [IsProbabilityMeasure μ]
    {t a : ℝ} (hat : a < t) (ht1 : t < 1) (ha1 : a < 1)
    (hcap : HasHaarColumnCapBound μ a) :
    μ (traceThresholdEvent n t) ≤ ENNReal.ofReal (haarTraceUnionBound n t a) := by
  let k := haarSmallBallIndex n t a
  let P : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
  have hk : k ≤ n := by
    by_cases hn : n = 0
    · subst n
      simp [k, haarSmallBallIndex]
    · exact (haarSmallBallIndex_lt_dimension (Nat.pos_of_ne_zero hn)
        hat.le ht1 ha1).le
  have hPcard : P.card ≤ 2 ^ n := by
    calc
      P.card = Nat.choose n k := by simp [P]
      _ ≤ 2 ^ n := Nat.choose_le_two_pow n k
  calc
    μ (traceThresholdEvent n t) ≤
        μ (⋃ S ∈ P, diagonalCapEvent S a) :=
      measure_mono (by
        simpa only [P, k] using
          traceThresholdEvent_subset_iUnion_diagonalCapEvent (n := n) (t := t) (a := a) ha1)
    _ ≤ ∑ S ∈ P, μ (diagonalCapEvent S a) :=
      measure_biUnion_finset_le P (fun S ↦ diagonalCapEvent S a)
    _ ≤ ∑ _S ∈ P, ENNReal.ofReal (diagonalCapProduct n k a) := by
      apply Finset.sum_le_sum
      intro S hS
      have hScard := (Finset.mem_powersetCard.mp hS).2
      simpa only [hScard] using hcap S
    _ = (P.card : ℝ≥0∞) * ENNReal.ofReal (diagonalCapProduct n k a) := by
      simp
    _ ≤ (2 ^ n : ℝ≥0∞) * ENNReal.ofReal (diagonalCapProduct n k a) := by
      have hpenn : (P.card : ℝ≥0∞) ≤ (2 ^ n : ℝ≥0∞) := by
        exact_mod_cast hPcard
      exact mul_le_mul_of_nonneg_right hpenn (by positivity)
    _ = ENNReal.ofReal (haarTraceUnionBound n t a) := by
      rw [two_pow_mul_diagonalCapProduct hk]
      rfl

/-- The union bound truncated by the probability-one bound. -/
theorem measure_traceThresholdEvent_le_smallBallBound {n : ℕ}
    (μ : Measure (OrthogonalMatrix n)) [IsProbabilityMeasure μ]
    {t a : ℝ} (hat : a < t) (ht1 : t < 1) (ha1 : a < 1)
    (hcap : HasHaarColumnCapBound μ a) :
    μ (traceThresholdEvent n t) ≤ haarTraceSmallBallBound n t a := by
  apply le_min prob_le_one
  exact measure_traceThresholdEvent_le_unionBound μ hat ht1 ha1 hcap

end UnionBound

section MetricBall

/-- Closed normalized Frobenius ball inside the orthogonal group. -/
def normalizedBallEvent {n : ℕ} (V : OrthogonalMatrix n) (R : ℝ) :
    Set (OrthogonalMatrix n) :=
  {U | normalizedDistance U V ≤ R}

theorem measurableSet_normalizedBallEvent {n : ℕ} (V : OrthogonalMatrix n) (R : ℝ) :
    MeasurableSet (normalizedBallEvent V R) := by
  change MeasurableSet ((fun U ↦ normalizedDistance U V) ⁻¹' Iic R)
  have hcont : Continuous (fun U ↦ normalizedDistance U V) := by
    unfold normalizedDistance frobeniusDistance
    exact (continuous_norm.comp (continuous_subtype_val.sub continuous_const)).div_const _
  exact measurableSet_Iic.preimage hcont.measurable

/-- A metric ball about the identity is contained in the corresponding trace event. -/
theorem normalizedBallEvent_one_subset_traceThresholdEvent {n : ℕ} (hn : 0 < n)
    (R : ℝ) :
    normalizedBallEvent (1 : OrthogonalMatrix n) R ⊆
      traceThresholdEvent n (1 - R ^ 2 / 2) := by
  intro U hU
  exact trace_ge_of_normalizedDistance_one_le hn U hU

/-- The complete identity-centered small-ball estimate from the column-cap product input. -/
theorem measure_normalizedBallEvent_one_le_haarSmallBallBound {n : ℕ}
    (μ : Measure (OrthogonalMatrix n)) [IsProbabilityMeasure μ]
    (hn : 0 < n) {R a : ℝ} (hR0 : 0 < R) (hRlt : R < Real.sqrt 2)
    (ha0 : 0 < a) (haR : a < 1 - R ^ 2 / 2)
    (hcap : HasHaarColumnCapBound μ a) :
    μ (normalizedBallEvent (1 : OrthogonalMatrix n) R) ≤
      haarSmallBallBound n R a := by
  have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRsq : R ^ 2 < Real.sqrt (2 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hR0.le (Real.sqrt_nonneg _)).2 hRlt
  rw [hsqrt] at hRsq
  have ht0 : 0 < 1 - R ^ 2 / 2 := by nlinarith
  have ht1 : 1 - R ^ 2 / 2 < 1 := by nlinarith [sq_pos_of_pos hR0]
  have ha1 : a < 1 := by linarith
  calc
    μ (normalizedBallEvent (1 : OrthogonalMatrix n) R) ≤
        μ (traceThresholdEvent n (1 - R ^ 2 / 2)) :=
      measure_mono (normalizedBallEvent_one_subset_traceThresholdEvent hn R)
    _ ≤ haarTraceSmallBallBound n (1 - R ^ 2 / 2) a :=
      measure_traceThresholdEvent_le_smallBallBound μ haR ht1 ha1 hcap
    _ = haarSmallBallBound n R a := rfl

/-- Left invariance moves every normalized Frobenius ball to one centered at the identity. -/
theorem haarProbability_normalizedBallEvent_eq_one {n : ℕ}
    (V : OrthogonalMatrix n) (R : ℝ) :
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (normalizedBallEvent V R) =
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (normalizedBallEvent 1 R) := by
  rw [show normalizedBallEvent V R =
      (fun U : OrthogonalMatrix n ↦ V⁻¹ * U) ⁻¹' normalizedBallEvent 1 R by
    ext U
    change normalizedDistance U V ≤ R ↔ normalizedDistance (V⁻¹ * U) 1 ≤ R
    have hdist : normalizedDistance (V⁻¹ * U) 1 = normalizedDistance U V := by
      simpa using normalizedDistance_mul_left V⁻¹ U V
    rw [hdist]]
  exact measure_preimage_mul
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
    V⁻¹ (normalizedBallEvent 1 R)

/-- Haar small-ball bound at an arbitrary center, conditional only on the explicit
one-step Haar-column statement isolated above. -/
theorem haarProbability_normalizedBallEvent_le_haarSmallBallBound {n : ℕ}
    (hn : 0 < n) {R a : ℝ} (hR0 : 0 < R) (hRlt : R < Real.sqrt 2)
    (ha0 : 0 < a) (haR : a < 1 - R ^ 2 / 2)
    (hcolumn : HasOneStepHaarColumnCapBound
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) a)
    (V : OrthogonalMatrix n) :
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (normalizedBallEvent V R) ≤ haarSmallBallBound n R a := by
  rw [haarProbability_normalizedBallEvent_eq_one V R]
  apply measure_normalizedBallEvent_one_le_haarSmallBallBound
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
    hn hR0 hRlt ha0 haR
  exact hasHaarColumnCapBound_of_oneStep
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
    ha0 (by
      have ht1 : 1 - R ^ 2 / 2 < 1 := by nlinarith [sq_pos_of_pos hR0]
      exact haR.trans ht1)
    hcolumn

end MetricBall

end RotationMixing

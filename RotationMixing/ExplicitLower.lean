import RotationMixing.LowerConstants
import RotationMixing.MetricEntropy
import RotationMixing.NormalizedSeparation
import RotationMixing.TotalVariation

/-!
# The explicit finite-dimensional lower bound

This file assembles the exact `1/4` support net, the Haar `1/2`-ball estimate, and the
support-neighborhood transport lemma into Theorem 2.2 of the manuscript.  In the sampler API,
`d` denotes the number of adjacent rotations in a sweep, so the matrix order is `d + 1`.

The theorem is stated from the two geometric inputs used by the manuscript: the sharp
`sqrt 2` Lipschitz estimate for one sweep, and the one-step conditional Haar-column cap bound.
Those inputs are named propositions rather than axioms, so their provenance remains visible in
the kernel-checked statement.
-/

open MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- At `R = 1/2` and `a = 3/4`, the general Haar small-ball expression is exactly the
constant `B_n` displayed in the manuscript. -/
theorem haarSmallBallBound_oneHalf_threeFourths (n : ℕ) :
    haarSmallBallBound n (1 / 2 : ℝ) (3 / 4 : ℝ) =
      ENNReal.ofReal (haarBallConstant n) := by
  have hfloor : ⌊(1 / 2 : ℝ) * (n : ℝ)⌋₊ = n / 2 := by
    rw [show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]
    exact Nat.floor_div_eq_div n 2
  simp only [haarSmallBallBound, haarTraceSmallBallBound, haarTraceUnionBound,
    haarSmallBallIndex, haarSmallBallSlope, haarBallConstant, halfDimensionExponent]
  norm_num [hfloor]

/-- The real-valued truncation `eta = min(1,L B)` agrees exactly with its `ENNReal` form. -/
theorem ofReal_separationError (n m : ℕ) :
    ENNReal.ofReal (separationError n m) =
      min 1 ((supportCoverCard n m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant n)) := by
  rw [separationError, ENNReal.ofReal_min]
  norm_num

/-- Conversion of a `1/4` normalized separation into mathlib's ambient Frobenius units and
back again. -/
theorem normalized_quarter_scale_cancel (n : ℕ) (hn : 0 < n) (q : ℝ≥0∞) :
    (ENNReal.ofReal (((1 / 2 : ℝ) - 1 / 4) * Real.sqrt n) * q) /
        ENNReal.ofReal (Real.sqrt n) =
      ENNReal.ofReal (1 / 4 : ℝ) * q := by
  rw [show ((1 / 2 : ℝ) - 1 / 4) * Real.sqrt n =
      (1 / 4 : ℝ) * Real.sqrt n by ring]
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [show ENNReal.ofReal (1 / 4) * ENNReal.ofReal √(n : ℝ) * q =
      (ENNReal.ofReal (1 / 4) * q) * ENNReal.ofReal √(n : ℝ) by ac_rfl]
  exact ENNReal.mul_div_cancel_right (by positivity) (by simp)

/-- The exact complement of the manuscript's truncated error term. -/
theorem ofReal_one_sub_separationError (n m : ℕ) :
    ENNReal.ofReal (1 - separationError n m) =
      1 - min 1 ((supportCoverCard n m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant n)) := by
  rw [ENNReal.ofReal_sub 1 (separationError_mem_unitInterval n m).1]
  norm_num
  congr 1
  exact ofReal_separationError n m

/-- The explicit lower bound of Theorem 2.2, with matrix order `d + 1`.

The result is uniform in all deterministic insertions `A` and the initial matrix `x`.  The two
hypotheses are precisely the sharp sweep-Lipschitz lemma and the conditional Haar-column lemma
used earlier in the manuscript. -/
theorem explicitLowerBound_succ (d m : ℕ) (hm : 0 < m)
    (hLip : AdjacentSweepSupLipschitz d (Real.sqrt 2))
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcolumn : HasOneStepHaarColumnCapBound
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) (3 / 4 : ℝ))
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
      normalizedWasserstein p (d + 1) (processLaw d m A x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  obtain ⟨Z, hZcard, _hZS, hnet⟩ :=
    exists_processSupport_cover_one_div_four d hm hLip A x
  have hcard : Z.card ≤ supportCoverCard (d + 1) m := by
    simpa [supportCoverCard] using hZcard
  have hRlt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hball : ∀ z ∈ Z,
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (haarBallConstant (d + 1)) := by
    intro z _hz
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact haarProbability_normalizedBallEvent_le_haarSmallBallBound
      (by omega : 0 < d + 1) (by norm_num) hRlt (by norm_num) (by norm_num)
      hcolumn z
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := processLaw d m A x)
    (target := haarProbability (OrthogonalMatrix (d + 1))) Z
    (measurableSet_samplerRange d m A x)
    (processLaw_samplerRange_eq_one d m A x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    (by simpa [samplerRange, processSupport] using hnet)
    hball hp
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hprod : (Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1)) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1)) :=
    mul_le_mul_of_nonneg_right hcardENN (by positivity)
  have hmin : min 1 ((Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1))) ≤
      min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) :=
    min_le_min_left 1 hprod
  have hq : ENNReal.ofReal (1 - separationError (d + 1) m) ≤
      1 - min 1 ((Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1))) := by
    calc
      ENNReal.ofReal (1 - separationError (d + 1) m) =
          1 - ENNReal.ofReal (separationError (d + 1) m) := by
        rw [ENNReal.ofReal_sub 1 (separationError_mem_unitInterval (d + 1) m).1]
        norm_num
      _ = 1 - min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) := by
        rw [ofReal_separationError]
      _ ≤ 1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
        tsub_le_tsub_left hmin 1
  have hroot := ENNReal.rpow_le_rpow hq
    (show 0 ≤ ((p : ℝ)⁻¹) by positivity)
  calc
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
        ENNReal.ofReal (1 / 4 : ℝ) *
          (1 - min 1 ((Z.card : ℝ≥0∞) *
            ENNReal.ofReal (haarBallConstant (d + 1)))) ^ ((p : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ normalizedWasserstein p (d + 1) (processLaw d m A x)
          (haarProbability (OrthogonalMatrix (d + 1))) := by
      rw [← normalized_quarter_scale_cancel (d + 1) (by omega)]
      exact hsep

end

end RotationMixing

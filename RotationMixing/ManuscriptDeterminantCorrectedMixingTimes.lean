import RotationMixing.DiagonalDeterminantCorrection
import RotationMixing.OrderedTreeCorrectedMixingTimes

/-!
# Mixing times for the manuscript's literal diagonal correction

This module gives the mixing-time API for the correction
`diag(-1, 1, …, 1)` specified in the manuscript, both for the path sampler
and for a deterministic ordered tree that may vary at every sweep.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Path-sampler accuracy and first hitting times -/

def ManuscriptDeterminantCorrectedNormalizedSweepAccurate
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    normalizedWasserstein 2 (d + 1)
      (manuscriptDeterminantCorrectedProcessLaw d m hd
        (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

def ManuscriptDeterminantCorrectedFrobeniusSweepAccurate
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    frobeniusWasserstein 2 (d + 1)
      (manuscriptDeterminantCorrectedProcessLaw d m hd
        (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

noncomputable def manuscriptDeterminantCorrectedNormalizedSweepMixingTime
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying
    (ManuscriptDeterminantCorrectedNormalizedSweepAccurate d hd A eps)

noncomputable def manuscriptDeterminantCorrectedFrobeniusSweepMixingTime
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying
    (ManuscriptDeterminantCorrectedFrobeniusSweepAccurate d hd A eps)

theorem manuscriptDeterminantCorrectedNormalizedSweepMixingTime_spec
    {d : ℕ} {hd : 1 ≤ d} {A : ℕ → OrthogonalMatrix (d + 1)}
    {eps : ℝ≥0∞}
    (h : ∃ m, ManuscriptDeterminantCorrectedNormalizedSweepAccurate
      d hd A eps m) :
    ManuscriptDeterminantCorrectedNormalizedSweepAccurate d hd A eps
      (manuscriptDeterminantCorrectedNormalizedSweepMixingTime d hd A eps) :=
  firstNatSatisfying_spec h

theorem manuscriptDeterminantCorrectedNormalizedSweepMixingTime_le
    {d : ℕ} {hd : 1 ≤ d} {A : ℕ → OrthogonalMatrix (d + 1)}
    {eps : ℝ≥0∞} {m : ℕ}
    (hm : ManuscriptDeterminantCorrectedNormalizedSweepAccurate
      d hd A eps m) :
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime d hd A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_le
    {d : ℕ} {hd : 1 ≤ d} {A : ℕ → OrthogonalMatrix (d + 1)}
    {eps : ℝ≥0∞} {m : ℕ}
    (hm : ManuscriptDeterminantCorrectedFrobeniusSweepAccurate
      d hd A eps m) :
    manuscriptDeterminantCorrectedFrobeniusSweepMixingTime d hd A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem manuscriptDeterminantCorrectedFrobeniusSweepAccurate_iff_normalized
    {d m : ℕ} (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) :
    ManuscriptDeterminantCorrectedFrobeniusSweepAccurate d hd A eps m ↔
      ManuscriptDeterminantCorrectedNormalizedSweepAccurate d hd A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) m := by
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  have hst : s ≠ ∞ := by simp [s]
  constructor
  · intro h x
    apply (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).2
    rw [mul_comm, ← frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega)]
    exact h x
  · intro h x
    rw [frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega), mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).1 (h x)

theorem manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_eq_normalized_div
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) :
    manuscriptDeterminantCorrectedFrobeniusSweepMixingTime d hd A eps =
      manuscriptDeterminantCorrectedNormalizedSweepMixingTime d hd A
        (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) := by
  apply firstNatSatisfying_congr
  exact fun m ↦
    manuscriptDeterminantCorrectedFrobeniusSweepAccurate_iff_normalized
      hd A eps

theorem manuscriptDeterminantCorrectedNormalizedSweepMixingTime_eq_frobenius_mul
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ≥0∞) :
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime d hd A eps =
      manuscriptDeterminantCorrectedFrobeniusSweepMixingTime d hd A
        (ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps) := by
  rw [manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_eq_normalized_div]
  have hs0 : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ 0 := by positivity
  have hst : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ ∞ := by simp
  rw [show ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps =
    eps * ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) by ac_rfl]
  rw [ENNReal.mul_div_cancel_right hs0 hst]

/-- Real-accuracy form of the first equality in `(mixingtimescaling)` for
the literal diagonal-corrected path sampler. -/
theorem
    manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_ofReal_eq_normalized_ofReal_div
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ) :
    manuscriptDeterminantCorrectedFrobeniusSweepMixingTime d hd A
        (ENNReal.ofReal eps) =
      manuscriptDeterminantCorrectedNormalizedSweepMixingTime d hd A
        (ENNReal.ofReal (eps / Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
  rw [manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_eq_normalized_div,
    ENNReal.ofReal_div_of_pos
      (by positivity : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ))]

/-- Real-accuracy form of the converse equality in `(mixingtimescaling)`
for the literal diagonal-corrected path sampler. -/
theorem
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime_ofReal_eq_frobenius_ofReal_mul
    (d : ℕ) (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1))
    (eps : ℝ) :
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime d hd A
        (ENNReal.ofReal eps) =
      manuscriptDeterminantCorrectedFrobeniusSweepMixingTime d hd A
        (ENNReal.ofReal (eps * Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
  rw [manuscriptDeterminantCorrectedNormalizedSweepMixingTime_eq_frobenius_mul]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

/-! ## Varying ordered-tree accuracy and first hitting times -/

def ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    normalizedWasserstein 2 (d + 1)
      (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd
        (orderedTreePrefix T m) (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

def ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) (m : ℕ) : Prop :=
  ∀ x : OrthogonalMatrix (d + 1),
    frobeniusWasserstein 2 (d + 1)
      (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd
        (orderedTreePrefix T m) (insertionPrefix A m) x)
      (specialOrthogonalHaarAmbient d hd) ≤ eps

noncomputable def
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying
    (ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd T A eps)

noncomputable def
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) : ℕ :=
  firstNatSatisfying
    (ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
      d hd T A eps)

theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_spec
    {d : ℕ} {hd : 1 ≤ d} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    (h : ∃ m,
      ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
        d hd T A eps m) :
    ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd T A eps
        (manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
          d hd T A eps) :=
  firstNatSatisfying_spec h

theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_le
    {d : ℕ} {hd : 1 ≤ d} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d hd T A eps m) :
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
      d hd T A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_le
    {d : ℕ} {hd : 1 ≤ d} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (hm : ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
      d hd T A eps m) :
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
      d hd T A eps ≤ m :=
  firstNatSatisfying_le ⟨m, hm⟩ hm

theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate_iff_normalized
    {d m : ℕ} (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
        d hd T A eps m ↔
      ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
        d hd T A (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) m := by
  let s : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  have hst : s ≠ ∞ := by simp [s]
  constructor
  · intro h x
    apply (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).2
    rw [mul_comm, ← frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega)]
    exact h x
  · intro h x
    rw [frobeniusWasserstein_eq_sqrt_mul_normalized
      (n := d + 1) (by omega), mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl hst)).1 (h x)

theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_eq_normalized_div
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
        d hd T A eps =
      manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
        d hd T A (eps / ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) := by
  apply firstNatSatisfying_congr
  exact fun m ↦
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate_iff_normalized
      hd T A eps

theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_eq_frobenius_mul
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
        d hd T A eps =
      manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
        d hd T A (ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps) := by
  rw [
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_eq_normalized_div]
  have hs0 : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ 0 := by positivity
  have hst : ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≠ ∞ := by simp
  rw [show ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) * eps =
    eps * ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) by ac_rfl]
  rw [ENNReal.mul_div_cancel_right hs0 hst]

/-- Real-accuracy first scaling equality for literal diagonal-corrected
varying ordered-tree sweeps. -/
theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_ofReal_eq_normalized_ofReal_div
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ) :
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
        d hd T A (ENNReal.ofReal eps) =
      manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
        d hd T A
          (ENNReal.ofReal (eps / Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
  rw [
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_eq_normalized_div,
    ENNReal.ofReal_div_of_pos
      (by positivity : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ))]

/-- Real-accuracy converse scaling equality for literal diagonal-corrected
varying ordered-tree sweeps. -/
theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_ofReal_eq_frobenius_ofReal_mul
    (d : ℕ) (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ) :
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
        d hd T A (ENNReal.ofReal eps) =
      manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
        d hd T A
          (ENNReal.ofReal (eps * Real.sqrt ((d + 1 : ℕ) : ℝ))) := by
  rw [
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_eq_frobenius_mul]
  congr 1
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

/-! ## Exact zero-time costs -/

@[simp] theorem manuscriptDeterminantCorrectedProcessLaw_zero_eq_diracProba
    (d : ℕ) (hd : 1 ≤ d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedProcessLaw d 0 hd A x =
      MeasureTheory.diracProba
        (manuscriptDeterminantCorrection d hd (A 0 * x)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (manuscriptDeterminantCorrection d hd)
      (processLaw d 0 A x : Measure _) =
    Measure.dirac (manuscriptDeterminantCorrection d hd (A 0 * x))
  rw [show (processLaw d 0 A x : Measure _) = Measure.dirac (A 0 * x) by
    exact congrArg ProbabilityMeasure.toMeasure
      (processLaw_zero_eq_diracProba d A x)]
  exact Measure.map_dirac'
    (measurable_manuscriptDeterminantCorrection d hd) (A 0 * x)

@[simp] theorem
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_eq_diracProba
    (d : ℕ) (hd : 1 ≤ d) (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw d 0 hd T A x =
      MeasureTheory.diracProba
        (manuscriptDeterminantCorrection d hd (A 0 * x)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (manuscriptDeterminantCorrection d hd)
      (orderedTreeProcessLaw d 0 T A x : Measure _) =
    Measure.dirac (manuscriptDeterminantCorrection d hd (A 0 * x))
  rw [show (orderedTreeProcessLaw d 0 T A x : Measure _) =
      Measure.dirac (A 0 * x) by
    exact congrArg ProbabilityMeasure.toMeasure
      (orderedTreeProcessLaw_zero_eq_diracProba d T A x)]
  exact Measure.map_dirac'
    (measurable_manuscriptDeterminantCorrection d hd) (A 0 * x)

theorem manuscriptDeterminantCorrectedProcessLaw_zero_normalizedWasserstein_two
    {d : ℕ} (hd : 1 ≤ d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d 0 hd A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [manuscriptDeterminantCorrectedProcessLaw_zero_eq_diracProba,
    normalizedWasserstein, frobeniusWasserstein,
    wasserstein_diracProba_specialOrthogonalHaarAmbient_two]
  exact independent_normalized_cost_eq_sqrt_two (by omega)

theorem
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_normalizedWasserstein_two
    {d : ℕ} (hd : 1 ≤ d) (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d 0 hd T A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_eq_diracProba,
    normalizedWasserstein, frobeniusWasserstein,
    wasserstein_diracProba_specialOrthogonalHaarAmbient_two]
  exact independent_normalized_cost_eq_sqrt_two (by omega)

theorem manuscriptDeterminantCorrectedProcessLaw_zero_frobeniusWasserstein_two
    {d : ℕ} (hd : 1 ≤ d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d 0 hd A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega),
    manuscriptDeterminantCorrectedProcessLaw_zero_normalizedWasserstein_two]

theorem
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_frobeniusWasserstein_two
    {d : ℕ} (hd : 1 ≤ d) (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d 0 hd T A x)
        (specialOrthogonalHaarAmbient d hd) =
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal (Real.sqrt 2) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega),
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_normalizedWasserstein_two]

/-! ## Literal path-sampler lower bounds -/

theorem
    exists_eventually_manuscriptDeterminantCorrected_normalized_lower_at_n_div_log_n
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd : 1 ≤ d) (m : ℕ), 0 < m → (m : ℝ) ≤ cDepth *
            (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) →
          ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
            (x : OrthogonalMatrix (d + 1)),
            ENNReal.ofReal eps <
              normalizedWasserstein 2 (d + 1)
                (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
                (specialOrthogonalHaarAmbient d hd) := by
  let r : ℝ := (eps + Real.sqrt 2) / 2
  have her : eps < r := by dsimp [r]; linarith
  have hr0 : 0 < r := heps.trans her
  have hr : r < Real.sqrt 2 := by dsimp [r]; linarith
  let q : ℝ := (r - eps) / (2 * r)
  have hq0 : 0 < q := by dsimp [q]; positivity
  obtain ⟨c, hc, hball⟩ := exists_haarSmallBallBound_le_exp_neg_sq
    (strongLowerRadius_pos hr0) (strongLowerRadius_lt_sqrt_two hr)
    (strongLowerCap_pos hr0 hr) (strongLowerCap_lt_traceThreshold hr0 hr)
  refine ⟨c / 12, by positivity, ?_⟩
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hball' : ∀ᶠ d : ℕ in atTop,
      haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
        ENNReal.ofReal (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2))) :=
    (tendsto_add_atTop_nat 1).eventually hball
  let K : ℕ := Nat.ceil (Real.pi * Real.sqrt 2 / strongLowerDelta r) + 1
  have hgrid : ∀ᶠ d : ℕ in atTop, K ≤ d + 1 :=
    eventually_atTop.2 ⟨K, fun d hd ↦ by omega⟩
  have hlog : ∀ᶠ d : ℕ in atTop,
      c / 12 ≤ Real.log (((d + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  have hNsq : Tendsto (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) ^ 2))
      atTop atTop := by
    simpa only [pow_two] using hN.atTop_mul_atTop₀ hN
  have hexponent : Tendsto
      (fun d : ℕ ↦ -(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))
      atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hNsq
    have hscaled := hneg.const_mul_atBot
      (show 0 < 3 * c / 4 by positivity)
    simpa only [Function.comp_apply, mul_neg, neg_mul] using hscaled
  have hupper : Tendsto
      (fun d : ℕ ↦ ENNReal.ofReal
        (Real.exp (-(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hexponent)
  have hsmall := hupper.eventually_lt_const (ENNReal.ofReal_pos.mpr hq0)
  filter_upwards [hball', hgrid, hlog, hsmall] with
    d hbd hgd hld hsd
  intro hd m hm hmd A x
  have hprod := strongLower_cover_mul_smallBall_le_uniformExponential
    hr hc hld hmd (by simpa [K] using hgd) hbd
  have herr :
      (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
          haarSmallBallBound (d + 1)
            (strongLowerRadius r) (strongLowerCap r) <
        ENNReal.ofReal q := hprod.trans_lt (by simpa using hsd)
  have hwitness :=
    ofReal_lt_strongLowerWitness_of_error_lt heps.le her herr
  exact hwitness.trans_le <|
    (manuscriptDeterminantCorrected_strongLowerWitness_le_wasserstein_one_pointwise
      d m hd hm A x hr0 hr).trans
      (normalizedWasserstein_one_le_two _ _)

theorem manuscriptDeterminantCorrected_absoluteLowerPointwise
    {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps)
    (hc : AbsoluteLowerConditions (d + 1) eps)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedProcessSupport_cover
      d hd hm (absoluteDelta_pos (n := d + 1) (by omega) heps) A x
  apply specialOrthogonal_absoluteLowerPointwise_of_cover hd hm hdepth heps hc
    (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
    (manuscriptDeterminantCorrectedProcessSupport d m hd A x)
    (measurableSet_manuscriptDeterminantCorrectedProcessSupport
      d m hd A x)
    (manuscriptDeterminantCorrectedProcessLaw_processSupport_eq_one
      d m hd A x) Z
  · simpa [absoluteCoverCard] using hZcard
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hZS z hz
    exact manuscriptDeterminantCorrection_det d hd U
  · exact hnet

theorem eventually_manuscriptDeterminantCorrected_absoluteLower_wasserstein_one
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 1 (d + 1)
            (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
            (specialOrthogonalHaarAmbient d hd) := by
  have hconditions : ∀ᶠ d : ℕ in atTop,
      AbsoluteLowerConditions (d + 1) eps :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_absoluteLowerConditions eps)
  filter_upwards [hconditions] with d hc
  intro hd m hm hdepth A x
  exact manuscriptDeterminantCorrected_absoluteLowerPointwise
    hd hm hdepth heps hc A x

theorem eventually_manuscriptDeterminantCorrected_absoluteLower_wasserstein_two
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 2 (d + 1)
            (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
            (specialOrthogonalHaarAmbient d hd) := by
  filter_upwards
      [eventually_manuscriptDeterminantCorrected_absoluteLower_wasserstein_one
        heps] with d hlower
  intro hd m hm hdepth A x
  exact (hlower hd m hm hdepth A x).trans_le
    (frobeniusWasserstein_one_le_two _ _)

theorem
    exists_eventually_manuscriptDeterminantCorrectedNormalizedSweepMixingTime_lower
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
          (∃ m, ManuscriptDeterminantCorrectedNormalizedSweepAccurate
            d hd A (ENNReal.ofReal eps) m) →
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
            (manuscriptDeterminantCorrectedNormalizedSweepMixingTime
              d hd A (ENNReal.ofReal eps) : ℝ) := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_manuscriptDeterminantCorrected_normalized_lower_at_n_div_log_n
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  filter_upwards [hlower] with d hld
  intro hd A hhit
  let t := manuscriptDeterminantCorrectedNormalizedSweepMixingTime
    d hd A (ENNReal.ofReal eps)
  have htAcc : ManuscriptDeterminantCorrectedNormalizedSweepAccurate
      d hd A (ENNReal.ofReal eps) t :=
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : ManuscriptDeterminantCorrectedNormalizedSweepAccurate
        d hd A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        normalizedWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedProcessLaw d 0 hd
            (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [manuscriptDeterminantCorrectedProcessLaw_zero_normalizedWasserstein_two]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (Real.sqrt_pos.2 (by norm_num))).2 hepslt
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hfar := hld hd t htpos ht.le (insertionPrefix A t)
      (1 : OrthogonalMatrix (d + 1))
    exact (not_lt_of_ge (htAcc 1)) hfar

theorem
    eventually_manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_lower_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
        (∃ m, ManuscriptDeterminantCorrectedFrobeniusSweepAccurate
          d hd A (ENNReal.ofReal eps) m) →
        ((d + 1 : ℕ) : ℝ) / 100 ≤
          (manuscriptDeterminantCorrectedFrobeniusSweepMixingTime
            d hd A (ENNReal.ofReal eps) : ℝ) := by
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsqrt : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hscale : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ)) * Real.sqrt 2)
      atTop atTop :=
    hsqrt.atTop_mul_const (Real.sqrt_pos.2 (by norm_num))
  have hzero := hscale.eventually_gt_atTop eps
  filter_upwards
      [eventually_manuscriptDeterminantCorrected_absoluteLower_wasserstein_two
        heps, hzero] with d hlower hzero
  intro hd A hhit
  let t := manuscriptDeterminantCorrectedFrobeniusSweepMixingTime
    d hd A (ENNReal.ofReal eps)
  have htAcc : ManuscriptDeterminantCorrectedFrobeniusSweepAccurate
      d hd A (ENNReal.ofReal eps) t := firstNatSatisfying_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 : ManuscriptDeterminantCorrectedFrobeniusSweepAccurate
        d hd A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        frobeniusWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedProcessLaw d 0 hd
            (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [manuscriptDeterminantCorrectedProcessLaw_zero_frobeniusWasserstein_two]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hzero
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hdepth : 100 * t ≤ d + 1 := by
      have htR : (t : ℝ) < ((d + 1 : ℕ) : ℝ) / 100 := ht
      have hcast : ((100 * t : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
        push_cast
        have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)).1 htR
        simpa [mul_comm] using h
      exact_mod_cast hcast.le
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar := hlower hd t htpos hdepth (insertionPrefix A t) x
    exact (not_lt_of_ge (htAcc x)) hfar

/-! ## Literal path-sampler numerical upper thresholds -/

theorem manuscriptDeterminantCorrectedNormalizedSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    ManuscriptDeterminantCorrectedNormalizedSweepAccurate d (by omega) A
      (ENNReal.ofReal eps) (normalizedSweepUpperCount d eps) := by
  intro x
  exact
    (manuscriptDeterminantCorrected_normalized_exponential_bound_unconditional
      d (normalizedSweepUpperCount d eps) hd
      (normalizedSweepUpperCount_pos d heps hepslt)
      (insertionPrefix A (normalizedSweepUpperCount d eps)) x).trans
        (ENNReal.ofReal_le_ofReal
          (normalized_exponential_at_upperCount_le d heps))

theorem manuscriptDeterminantCorrectedNormalizedSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime d (by omega) A
        (ENNReal.ofReal eps) ≤ normalizedSweepUpperCount d eps :=
  manuscriptDeterminantCorrectedNormalizedSweepMixingTime_le
    (manuscriptDeterminantCorrectedNormalizedSweepAccurate_upperCount
      d hd heps hepslt A)

theorem manuscriptDeterminantCorrectedFrobeniusSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    ManuscriptDeterminantCorrectedFrobeniusSweepAccurate d (by omega) A
      (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
  by_cases hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)
  · intro x
    exact
      (manuscriptDeterminantCorrected_frobenius_exponential_bound_unconditional
        d (frobeniusSweepUpperCount d eps) hd
        (frobeniusSweepUpperCount_pos_of_lt d heps hepslt)
        (insertionPrefix A (frobeniusSweepUpperCount d eps)) x).trans
          (ENNReal.ofReal_le_ofReal
            (frobenius_exponential_at_upperCount_le_of_lt d heps))
  · have hepsge : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ eps :=
      le_of_not_gt hepslt
    have hcount : frobeniusSweepUpperCount d eps = 0 := by
      rw [frobeniusSweepUpperCount, Nat.ceil_eq_zero]
      have hratio : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) / eps ≤ 1 :=
        (div_le_one heps).2 hepsge
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity) hratio)
    rw [hcount]
    intro x
    rw [manuscriptDeterminantCorrectedProcessLaw_zero_frobeniusWasserstein_two]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt 2 ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left sqrt_two_lt_pi.le (Real.sqrt_nonneg _)
      _ = Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ eps := hepsge

theorem manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedFrobeniusSweepMixingTime d (by omega) A
        (ENNReal.ofReal eps) ≤ frobeniusSweepUpperCount d eps :=
  manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_le
    (manuscriptDeterminantCorrectedFrobeniusSweepAccurate_upperCount
      d hd heps A)

/-! ## Literal path-sampler mixing-time corollaries -/

theorem manuscriptDeterminantCorrectedNormalizedSweepMixingTime_gap
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd1 : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
              (manuscriptDeterminantCorrectedNormalizedSweepMixingTime
                d hd1 A (ENNReal.ofReal eps) : ℝ) ∧
            manuscriptDeterminantCorrectedNormalizedSweepMixingTime
                d hd1 A (ENNReal.ofReal eps) ≤
              normalizedSweepUpperCount d eps := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_manuscriptDeterminantCorrectedNormalizedSweepMixingTime_lower
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [hlower, hdlarge] with d hld hd
  intro hd1 A
  have hacc :=
    manuscriptDeterminantCorrectedNormalizedSweepAccurate_upperCount
      d hd heps hepslt A
  have hacc' : ManuscriptDeterminantCorrectedNormalizedSweepAccurate
      d hd1 A (ENNReal.ofReal eps) (normalizedSweepUpperCount d eps) := by
    simpa only using hacc
  exact ⟨hld hd1 A ⟨normalizedSweepUpperCount d eps, hacc'⟩,
    manuscriptDeterminantCorrectedNormalizedSweepMixingTime_le hacc'⟩

theorem manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_gap_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd1 : 1 ≤ d) (A : ℕ → OrthogonalMatrix (d + 1)),
        ((d + 1 : ℕ) : ℝ) / 100 ≤
            (manuscriptDeterminantCorrectedFrobeniusSweepMixingTime
              d hd1 A (ENNReal.ofReal eps) : ℝ) ∧
          manuscriptDeterminantCorrectedFrobeniusSweepMixingTime
              d hd1 A (ENNReal.ofReal eps) ≤
            frobeniusSweepUpperCount d eps := by
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards
      [eventually_manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_lower_oneHundred
        heps, hdlarge] with d hld hd
  intro hd1 A
  have hacc :=
    manuscriptDeterminantCorrectedFrobeniusSweepAccurate_upperCount
      d hd heps A
  have hacc' : ManuscriptDeterminantCorrectedFrobeniusSweepAccurate
      d hd1 A (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
    simpa only using hacc
  exact ⟨hld hd1 A ⟨frobeniusSweepUpperCount d eps, hacc'⟩,
    manuscriptDeterminantCorrectedFrobeniusSweepMixingTime_le hacc'⟩

/-! ## Literal varying-tree numerical upper thresholds -/

theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
      d (by omega) T A (ENNReal.ofReal eps)
        (normalizedSweepUpperCount d eps) := by
  intro x
  exact
    (manuscriptDeterminantCorrectedOrderedTree_normalized_exponential_bound_unconditional
      d (normalizedSweepUpperCount d eps) hd
      (normalizedSweepUpperCount_pos d heps hepslt)
      (orderedTreePrefix T (normalizedSweepUpperCount d eps))
      (insertionPrefix A (normalizedSweepUpperCount d eps)) x).trans
        (ENNReal.ofReal_le_ofReal
          (normalized_exponential_at_upperCount_le d heps))

theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ}
    (heps : 0 < eps) (hepslt : eps < Real.sqrt 2)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
        d (by omega) T A (ENNReal.ofReal eps) ≤
      normalizedSweepUpperCount d eps :=
  manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_le
    (manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate_upperCount
      d hd heps hepslt T A)

theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
      d (by omega) T A (ENNReal.ofReal eps)
        (frobeniusSweepUpperCount d eps) := by
  by_cases hepslt : eps < Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ)
  · intro x
    exact
      (manuscriptDeterminantCorrectedOrderedTree_frobenius_exponential_bound_unconditional
        d (frobeniusSweepUpperCount d eps) hd
        (frobeniusSweepUpperCount_pos_of_lt d heps hepslt)
        (orderedTreePrefix T (frobeniusSweepUpperCount d eps))
        (insertionPrefix A (frobeniusSweepUpperCount d eps)) x).trans
          (ENNReal.ofReal_le_ofReal
            (frobenius_exponential_at_upperCount_le_of_lt d heps))
  · have hepsge : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) ≤ eps :=
      le_of_not_gt hepslt
    have hcount : frobeniusSweepUpperCount d eps = 0 := by
      rw [frobeniusSweepUpperCount, Nat.ceil_eq_zero]
      have hratio : Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) / eps ≤ 1 :=
        (div_le_one heps).2 hepsge
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (Real.log_nonpos (by positivity) hratio)
    rw [hcount]
    intro x
    rw [
      manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_frobeniusWasserstein_two]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.sqrt 2 ≤
          Real.sqrt ((d + 1 : ℕ) : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_left sqrt_two_lt_pi.le (Real.sqrt_nonneg _)
      _ = Real.pi * Real.sqrt ((d + 1 : ℕ) : ℝ) := by ring
      _ ≤ eps := hepsge

theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_le_upperCount
    (d : ℕ) (hd : 2 ≤ d) {eps : ℝ} (heps : 0 < eps)
    (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
        d (by omega) T A (ENNReal.ofReal eps) ≤
      frobeniusSweepUpperCount d eps :=
  manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_le
    (manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate_upperCount
      d hd heps T A)

/-! ## Literal varying-tree lower bounds -/

/-- Pointwise retained-volume lower bound specialized to the manuscript's
literal diagonal correction and an arbitrary ordered tree at every sweep.

The `mixing` infix keeps this helper disjoint from the structural lower-bound
API in `DiagonalDeterminantCorrection`. -/
theorem
    manuscriptDeterminantCorrectedOrderedTree_mixingStrongLowerPointwise
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ENNReal.ofReal r *
        (1 - min 1
          ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
            haarSmallBallBound (d + 1)
              (strongLowerRadius r) (strongLowerCap r))) ≤
      normalizedWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) := by
  exact
    manuscriptDeterminantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_pointwise
      d m hd hm T A x hr0 hr

/-- Pointwise fixed-absolute-accuracy obstruction for the literal
diagonal-corrected varying-tree sampler. -/
theorem
    manuscriptDeterminantCorrectedOrderedTree_mixingAbsoluteLowerPointwise
    {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m)
    (hdepth : 100 * m ≤ d + 1)
    {eps : ℝ} (heps : 0 < eps)
    (hc : AbsoluteLowerConditions (d + 1) eps)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ENNReal.ofReal eps <
      frobeniusWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedOrderedTreeProcessSupport_cover
      hd hm (absoluteDelta_pos (n := d + 1) (by omega) heps) T A x
  apply specialOrthogonal_absoluteLowerPointwise_of_cover
    hd hm hdepth heps hc
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x)
    (manuscriptDeterminantCorrectedOrderedTreeProcessSupport
      d m hd T A x)
    (measurableSet_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
      d m hd T A x)
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw_support_eq_one
      d m hd T A x)
    Z
  · simpa [absoluteCoverCard] using hZcard
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hZS z hz
    exact manuscriptDeterminantCorrection_det d hd U
  · exact hnet

/-- At every fixed normalized accuracy below `sqrt 2`, the literal
diagonal-corrected varying-tree sampler remains farther than that accuracy
through a positive multiple of `(d+1) / log (d+1)` sweeps. -/
theorem
    exists_eventually_manuscriptDeterminantCorrectedOrderedTree_normalized_lower_at_n_div_log_n
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd : 1 ≤ d) (m : ℕ), 0 < m → (m : ℝ) ≤ cDepth *
            (((d + 1 : ℕ) : ℝ) / Real.log ((d + 1 : ℕ) : ℝ)) →
          ∀ (T : Fin m → OrderedRootedTree d)
            (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
            (x : OrthogonalMatrix (d + 1)),
            ENNReal.ofReal eps <
              normalizedWasserstein 2 (d + 1)
                (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
                  d m hd T A x)
                (specialOrthogonalHaarAmbient d hd) := by
  let r : ℝ := (eps + Real.sqrt 2) / 2
  have her : eps < r := by dsimp [r]; linarith
  have hr0 : 0 < r := heps.trans her
  have hr : r < Real.sqrt 2 := by dsimp [r]; linarith
  let q : ℝ := (r - eps) / (2 * r)
  have hq0 : 0 < q := by dsimp [q]; positivity
  obtain ⟨c, hc, hball⟩ := exists_haarSmallBallBound_le_exp_neg_sq
    (strongLowerRadius_pos hr0) (strongLowerRadius_lt_sqrt_two hr)
    (strongLowerCap_pos hr0 hr) (strongLowerCap_lt_traceThreshold hr0 hr)
  refine ⟨c / 12, by positivity, ?_⟩
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hball' : ∀ᶠ d : ℕ in atTop,
      haarSmallBallBound (d + 1) (strongLowerRadius r) (strongLowerCap r) ≤
        ENNReal.ofReal (Real.exp (-c * (((d + 1 : ℕ) : ℝ) ^ 2))) :=
    (tendsto_add_atTop_nat 1).eventually hball
  let K : ℕ := Nat.ceil (Real.pi * Real.sqrt 2 / strongLowerDelta r) + 1
  have hgrid : ∀ᶠ d : ℕ in atTop, K ≤ d + 1 :=
    eventually_atTop.2 ⟨K, fun d hd ↦ by omega⟩
  have hlog : ∀ᶠ d : ℕ in atTop,
      c / 12 ≤ Real.log (((d + 1 : ℕ) : ℝ)) :=
    (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop _
  have hNsq : Tendsto (fun d : ℕ ↦ (((d + 1 : ℕ) : ℝ) ^ 2))
      atTop atTop := by
    simpa only [pow_two] using hN.atTop_mul_atTop₀ hN
  have hexponent : Tendsto
      (fun d : ℕ ↦ -(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))
      atTop atBot := by
    have hneg := tendsto_neg_atTop_atBot.comp hNsq
    have hscaled := hneg.const_mul_atBot
      (show 0 < 3 * c / 4 by positivity)
    simpa only [Function.comp_apply, mul_neg, neg_mul] using hscaled
  have hupper : Tendsto
      (fun d : ℕ ↦ ENNReal.ofReal
        (Real.exp (-(3 * c / 4) * (((d + 1 : ℕ) : ℝ) ^ 2))))
      atTop (nhds 0) := by
    simpa [Function.comp_def] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hexponent)
  have hsmall := hupper.eventually_lt_const (ENNReal.ofReal_pos.mpr hq0)
  filter_upwards [hball', hgrid, hlog, hsmall] with
    d hbd hgd hld hsd
  intro hd m hm hmd T A x
  have hprod := strongLower_cover_mul_smallBall_le_uniformExponential
    hr hc hld hmd (by simpa [K] using hgd) hbd
  have herr :
      (strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
          haarSmallBallBound (d + 1)
            (strongLowerRadius r) (strongLowerCap r) <
        ENNReal.ofReal q := hprod.trans_lt (by simpa using hsd)
  have hwitness :=
    ofReal_lt_strongLowerWitness_of_error_lt heps.le her herr
  exact hwitness.trans_le <|
    (manuscriptDeterminantCorrectedOrderedTree_mixingStrongLowerPointwise
      d m hd hm T A x hr0 hr).trans
      (normalizedWasserstein_one_le_two _ _)

/-- The manuscript's precise eventual Frobenius-`W₁` obstruction for the
literal diagonal-corrected varying-tree sampler. -/
theorem
    eventually_manuscriptDeterminantCorrectedOrderedTree_mixingAbsoluteLower_wasserstein_one
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (T : Fin m → OrderedRootedTree d)
        (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 1 (d + 1)
            (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
              d m hd T A x)
            (specialOrthogonalHaarAmbient d hd) := by
  have hconditions : ∀ᶠ d : ℕ in atTop,
      AbsoluteLowerConditions (d + 1) eps :=
    (tendsto_add_atTop_nat 1).eventually
      (eventually_absoluteLowerConditions eps)
  filter_upwards [hconditions] with d hc
  intro hd m hm hdepth T A x
  exact
    manuscriptDeterminantCorrectedOrderedTree_mixingAbsoluteLowerPointwise
      hd hm hdepth heps hc T A x

theorem
    eventually_manuscriptDeterminantCorrectedOrderedTree_mixingAbsoluteLower_wasserstein_two
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (m : ℕ), 0 < m → 100 * m ≤ d + 1 →
      ∀ (T : Fin m → OrderedRootedTree d)
        (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
        (x : OrthogonalMatrix (d + 1)),
        ENNReal.ofReal eps <
          frobeniusWasserstein 2 (d + 1)
            (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
              d m hd T A x)
            (specialOrthogonalHaarAmbient d hd) := by
  filter_upwards
      [eventually_manuscriptDeterminantCorrectedOrderedTree_mixingAbsoluteLower_wasserstein_one
        heps] with d hlower
  intro hd m hm hdepth T A x
  exact (hlower hd m hm hdepth T A x).trans_le
    (frobeniusWasserstein_one_le_two _ _)

/-! ## Literal varying-tree mixing-time lower bounds -/

theorem
    exists_eventually_manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_lower
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
          (A : ℕ → OrthogonalMatrix (d + 1)),
          (∃ m,
            ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
              d hd T A (ENNReal.ofReal eps) m) →
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
            (manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
              d hd T A (ENNReal.ofReal eps) : ℝ) := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_manuscriptDeterminantCorrectedOrderedTree_normalized_lower_at_n_div_log_n
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  filter_upwards [hlower] with d hld
  intro hd T A hhit
  let t :=
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
      d hd T A (ENNReal.ofReal eps)
  have htAcc :
      ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
        d hd T A (ENNReal.ofReal eps) t :=
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_spec
      hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 :
        ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
          d hd T A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        normalizedWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d 0 hd
            (orderedTreePrefix T 0) (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [
        manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_normalizedWasserstein_two]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (Real.sqrt_pos.2 (by norm_num))).2 hepslt
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hfar := hld hd t htpos ht.le (orderedTreePrefix T t)
      (insertionPrefix A t) (1 : OrthogonalMatrix (d + 1))
    exact (not_lt_of_ge (htAcc 1)) hfar

theorem
    eventually_manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_lower_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
        (A : ℕ → OrthogonalMatrix (d + 1)),
        (∃ m,
          ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
            d hd T A (ENNReal.ofReal eps) m) →
        ((d + 1 : ℕ) : ℝ) / 100 ≤
          (manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
            d hd T A (ENNReal.ofReal eps) : ℝ) := by
  have hN : Tendsto (fun d : ℕ ↦ ((d + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsqrt : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hN
  have hscale : Tendsto
      (fun d : ℕ ↦ Real.sqrt (((d + 1 : ℕ) : ℝ)) * Real.sqrt 2)
      atTop atTop :=
    hsqrt.atTop_mul_const (Real.sqrt_pos.2 (by norm_num))
  have hzero := hscale.eventually_gt_atTop eps
  filter_upwards
      [eventually_manuscriptDeterminantCorrectedOrderedTree_mixingAbsoluteLower_wasserstein_two
        heps, hzero] with d hlower hzero
  intro hd T A hhit
  let t :=
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
      d hd T A (ENNReal.ofReal eps)
  have htAcc :
      ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
        d hd T A (ENNReal.ofReal eps) t :=
    firstNatSatisfying_spec hhit
  apply le_of_not_gt
  intro ht
  by_cases ht0 : t = 0
  · have htAcc0 :
        ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
          d hd T A (ENNReal.ofReal eps) 0 := by
      simpa [t, ht0] using htAcc
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar : ENNReal.ofReal eps <
        frobeniusWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d 0 hd
            (orderedTreePrefix T 0) (insertionPrefix A 0) x)
          (specialOrthogonalHaarAmbient d hd) := by
      rw [
        manuscriptDeterminantCorrectedOrderedTreeProcessLaw_zero_frobeniusWasserstein_two]
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hzero
    exact (not_lt_of_ge (htAcc0 x)) hfar
  · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
    have hdepth : 100 * t ≤ d + 1 := by
      have htR : (t : ℝ) < ((d + 1 : ℕ) : ℝ) / 100 := ht
      have hcast : ((100 * t : ℕ) : ℝ) < ((d + 1 : ℕ) : ℝ) := by
        push_cast
        have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 100)).1 htR
        simpa [mul_comm] using h
      exact_mod_cast hcast.le
    let x : OrthogonalMatrix (d + 1) := 1
    have hfar := hlower hd t htpos hdepth (orderedTreePrefix T t)
      (insertionPrefix A t) x
    exact (not_lt_of_ge (htAcc x)) hfar

/-! ## Literal varying-tree mixing-time corollaries -/

/-- The fixed-normalized-accuracy logarithmic gap for the manuscript's
literal correction, uniformly over all deterministic varying-tree and
insertion schedules. -/
theorem
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_gap
    {eps : ℝ} (heps : 0 < eps) (hepslt : eps < Real.sqrt 2) :
    ∃ cDepth : ℝ, 0 < cDepth ∧
      ∀ᶠ d : ℕ in atTop,
        ∀ (hd1 : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
          (A : ℕ → OrthogonalMatrix (d + 1)),
          cDepth * (((d + 1 : ℕ) : ℝ) /
              Real.log ((d + 1 : ℕ) : ℝ)) ≤
              (manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
                d hd1 T A (ENNReal.ofReal eps) : ℝ) ∧
            manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime
                d hd1 T A (ENNReal.ofReal eps) ≤
              normalizedSweepUpperCount d eps := by
  obtain ⟨cDepth, hcDepth, hlower⟩ :=
    exists_eventually_manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_lower
      heps hepslt
  refine ⟨cDepth, hcDepth, ?_⟩
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards [hlower, hdlarge] with d hld hd
  intro hd1 T A
  have hacc :=
    manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate_upperCount
      d hd heps hepslt T A
  have hacc' :
      ManuscriptDeterminantCorrectedOrderedTreeNormalizedSweepAccurate
        d hd1 T A (ENNReal.ofReal eps)
          (normalizedSweepUpperCount d eps) := by
    simpa only using hacc
  exact
    ⟨hld hd1 T A ⟨normalizedSweepUpperCount d eps, hacc'⟩,
      manuscriptDeterminantCorrectedOrderedTreeNormalizedSweepMixingTime_le
        hacc'⟩

/-- The fixed-absolute-accuracy gap for the manuscript's literal correction,
with the explicit lower constant `c_* = 1/100`, uniformly over all
deterministic varying-tree and insertion schedules. -/
theorem
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_gap_oneHundred
    {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ d : ℕ in atTop,
      ∀ (hd1 : 1 ≤ d) (T : ℕ → OrderedRootedTree d)
        (A : ℕ → OrthogonalMatrix (d + 1)),
        ((d + 1 : ℕ) : ℝ) / 100 ≤
            (manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
              d hd1 T A (ENNReal.ofReal eps) : ℝ) ∧
          manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime
              d hd1 T A (ENNReal.ofReal eps) ≤
            frobeniusSweepUpperCount d eps := by
  have hdlarge : ∀ᶠ d : ℕ in atTop, 2 ≤ d :=
    eventually_atTop.2 ⟨2, fun d hd ↦ hd⟩
  filter_upwards
      [eventually_manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_lower_oneHundred
        heps, hdlarge] with d hld hd
  intro hd1 T A
  have hacc :=
    manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate_upperCount
      d hd heps T A
  have hacc' :
      ManuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepAccurate
        d hd1 T A (ENNReal.ofReal eps) (frobeniusSweepUpperCount d eps) := by
    simpa only using hacc
  exact
    ⟨hld hd1 T A ⟨frobeniusSweepUpperCount d eps, hacc'⟩,
      manuscriptDeterminantCorrectedOrderedTreeFrobeniusSweepMixingTime_le
        hacc'⟩

end

end RotationMixing

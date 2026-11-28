import RotationMixing.DeterminantCorrection
import RotationMixing.DimensionTwo
import RotationMixing.OrderedTreeResults
import RotationMixing.OrderedTreeUpper
import RotationMixing.OrderedTreeLocal

/-!
# Determinant-corrected ordered-tree samplers

This file packages the determinant correction from `DeterminantCorrection`
for a deterministic, time-varying schedule of ordered rooted trees.  It also
records the exact dimension-two identification and transfers the support,
lower-bound, singularity, and conditional contraction results.
-/

open Filter MeasureTheory Set Asymptotics
open scoped ENNReal Topology Matrix.Norms.Frobenius NNReal

namespace RotationMixing

noncomputable section

/-! ## Corrected law and exact support -/

/-- The ordered-tree sampler followed by the exact left determinant
correction `U ↦ J_(det U) U`. -/
def determinantCorrectedOrderedTreeProcessLaw
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (orderedTreeProcessLaw d m T A x).map
    (measurable_determinantCorrection d hd).aemeasurable

/-- Total-dimension wrapper for asymptotic ordered-tree statements. -/
def determinantCorrectedOrderedTreeProcessLawAllDimensions
    (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  if hd : 1 ≤ d then
    determinantCorrectedOrderedTreeProcessLaw d m hd T A x
  else
    orderedTreeProcessLaw d m T A x

theorem determinantCorrectedOrderedTreeProcessLawAllDimensions_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    determinantCorrectedOrderedTreeProcessLawAllDimensions d m T A x =
      determinantCorrectedOrderedTreeProcessLaw d m hd T A x := by
  simp only [determinantCorrectedOrderedTreeProcessLawAllDimensions, dif_pos hd]

/-- Every sample of the corrected ordered-tree law has determinant one. -/
theorem determinantCorrectedOrderedTreeProcessLaw_det_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedOrderedTreeProcessLaw d m hd T A x :
      Measure (OrthogonalMatrix (d + 1)))
        {U | Matrix.det U.1 = 1} = 1 := by
  rw [determinantCorrectedOrderedTreeProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_determinantCorrection d hd)]
  · rw [show determinantCorrection d hd ⁻¹' {U | U.1.det = 1} = Set.univ by
      ext U
      change (determinantCorrection d hd U).1.det = 1 ↔ U ∈ Set.univ
      rw [determinantCorrection_det]
      simp]
    exact measure_univ
  · exact isClosed_eq continuous_subtype_val.matrix_det
      continuous_const |>.measurableSet

/-- Exact compact range of the corrected ordered-tree sampler. -/
def determinantCorrectedOrderedTreeProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  determinantCorrection d hd '' orderedTreeProcessSupport d m T A x

theorem isCompact_determinantCorrectedOrderedTreeProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact (determinantCorrectedOrderedTreeProcessSupport d m hd T A x) := by
  exact (isCompact_orderedTreeProcessSupport d m T A x).image
    (continuous_determinantCorrection d hd)

theorem measurableSet_determinantCorrectedOrderedTreeProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet
      (determinantCorrectedOrderedTreeProcessSupport d m hd T A x) :=
  (isCompact_determinantCorrectedOrderedTreeProcessSupport
    d m hd T A x).isClosed.measurableSet

theorem determinantCorrectedOrderedTreeProcessLaw_support_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedOrderedTreeProcessLaw d m hd T A x :
      Measure (OrthogonalMatrix (d + 1)))
        (determinantCorrectedOrderedTreeProcessSupport d m hd T A x) = 1 := by
  rw [determinantCorrectedOrderedTreeProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_determinantCorrection d hd)
      (measurableSet_determinantCorrectedOrderedTreeProcessSupport
        d m hd T A x)]
  apply le_antisymm prob_le_one
  rw [← orderedTreeProcessLaw_support_eq_one d m T A x]
  apply measure_mono
  intro U hU
  exact ⟨U, hU, rfl⟩

/-! ## A parity-preserving sharp grid -/

theorem orthogonalMatrixParity_orderedTreeProcessOutput_eq_of_permutations_eq
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m)
    (hperm : ∀ t, (omega t).2 = (omega' t).2) :
    orthogonalMatrixParity (orderedTreeProcessOutput d m T A x omega) =
      orthogonalMatrixParity (orderedTreeProcessOutput d m T A x omega') := by
  unfold orthogonalMatrixParity
  rw [orderedTreeProcessOutput_det_eq_of_permutations_eq
    d m T A x omega omega' hperm]

/-- Corrected versions of all ordered-tree grid centers. -/
def determinantCorrectedOrderedTreeProcessGridCenters
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Finset (OrthogonalMatrix (d + 1)) := by
  classical
  exact Finset.univ.image (fun g : ProcessGridIndex d m q ↦
    determinantCorrection d hd (orderedTreeProcessGridCenter d m q T A x g))

theorem card_determinantCorrectedOrderedTreeProcessGridCenters_le
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedOrderedTreeProcessGridCenters
      d m q hd T A x).card ≤
      Nat.factorial (d + 1) ^ m * q ^ (m * d) := by
  classical
  calc
    (determinantCorrectedOrderedTreeProcessGridCenters
        d m q hd T A x).card ≤
        (Finset.univ : Finset (ProcessGridIndex d m q)).card :=
      Finset.card_image_le
    _ = Fintype.card (ProcessGridIndex d m q) := Finset.card_univ
    _ = Nat.factorial (d + 1) ^ m * q ^ (m * d) :=
      card_processGridIndex d m q

theorem determinantCorrectedOrderedTreeProcessGridCenters_isNet
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d) (hq : 0 < q)
    (T : Fin m → OrderedRootedTree d) {C : ℝ}
    (hLip : ∀ t, OrderedTreeSweepSupLipschitz d (T t) C)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∀ y ∈ determinantCorrectedOrderedTreeProcessSupport d m hd T A x,
      ∃ z ∈ determinantCorrectedOrderedTreeProcessGridCenters
          d m q hd T A x,
        z ∈ determinantCorrectedOrderedTreeProcessSupport d m hd T A x ∧
        normalizedDistance y z ≤ (m : ℝ) * (C * (Real.pi / q)) := by
  classical
  rintro y ⟨y₀, ⟨omega, rfl⟩, rfl⟩
  obtain ⟨g, hcoord, hperm⟩ :=
    exists_processGridRandomness_approx d m q hq omega
  let omega' : ProcessRandomness d m := processGridRandomness d m q g
  let z₀ : OrthogonalMatrix (d + 1) :=
    orderedTreeProcessGridCenter d m q T A x g
  refine ⟨determinantCorrection d hd z₀, ?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩
  · refine ⟨z₀, ?_, rfl⟩
    exact orderedTreeProcessGridCenter_mem_support d m q T A x g
  · rw [normalizedDistance_determinantCorrection_eq_of_parity_eq d hd]
    · exact normalizedDistance_orderedTreeProcessOutput_le_of_sup
        d m T hLip A x omega omega' hcoord
          (fun t ↦ (hperm t).symm)
    · exact
        orthogonalMatrixParity_orderedTreeProcessOutput_eq_of_permutations_eq
          d m T A x omega omega' (fun t ↦ (hperm t).symm)

theorem exists_determinantCorrectedOrderedTreeProcessSupport_cover
    {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m *
        coverGridSize m delta ^ (m * d) ∧
      (∀ z ∈ Z,
        z ∈ determinantCorrectedOrderedTreeProcessSupport d m hd T A x) ∧
      ∀ y ∈ determinantCorrectedOrderedTreeProcessSupport d m hd T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  classical
  let q := coverGridSize m delta
  have hq : 0 < q := coverGridSize_pos hm hdelta
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let Z := determinantCorrectedOrderedTreeProcessGridCenters d m q hd T A x
  refine ⟨Z,
    card_determinantCorrectedOrderedTreeProcessGridCenters_le
      d m q hd T A x, ?_, ?_⟩
  · intro z hz
    dsimp only [Z, determinantCorrectedOrderedTreeProcessGridCenters] at hz
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨orderedTreeProcessGridCenter d m q T A x g,
      orderedTreeProcessGridCenter_mem_support d m q T A x g, rfl⟩
  · intro y hy
    obtain ⟨z, hz, _, hdist⟩ :=
      determinantCorrectedOrderedTreeProcessGridCenters_isNet
        d m q hd hq T
        (fun t ↦ orderedTreeSweepSupLipschitz_sharp d (T t) (by omega))
        A x y hy
    refine ⟨z, hz, ?_⟩
    exact hdist.trans (by
      simpa [q, mul_assoc] using coverGridSize_radius_le hm hdelta)

theorem exists_determinantCorrectedOrderedTreeProcessSupport_cover_one_div_four
    {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m * (40 * m) ^ (m * d) ∧
      (∀ z ∈ Z,
        z ∈ determinantCorrectedOrderedTreeProcessSupport d m hd T A x) ∧
      ∀ y ∈ determinantCorrectedOrderedTreeProcessSupport d m hd T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ (1 / 4 : ℝ) := by
  obtain ⟨Z, hcard, hZS, hnet⟩ :=
    exists_determinantCorrectedOrderedTreeProcessSupport_cover
      hd hm (by norm_num : (0 : ℝ) < 1 / 4) T A x
  refine ⟨Z, ?_, hZS, hnet⟩
  exact hcard.trans (Nat.mul_le_mul_left _ <|
    Nat.pow_le_pow_left (coverGridSize_one_div_four_le m) _)

/-! ## Conditional sharp upper bounds -/

/-- The corrected realization of the left component process is exactly the
determinant-corrected ordered-tree law. -/
theorem orderedTreeProcessComponentPair_correctedRealizedLeft_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).realizedLeft
        (determinantCorrectedRealization d hd)
        (measurable_determinantCorrectedRealization d hd) =
      determinantCorrectedOrderedTreeProcessLaw d m hd T A x := by
  rw [← MatchedComponentPair.realizedLeft_map_determinantCorrection
    d hd (orderedTreeProcessComponentPair d m hd T A x)]
  rw [orderedTreeProcessComponentPair_realizedLeft_eq]
  rfl

/-- At positive depth the corrected right realization is Haar on `SO`. -/
theorem orderedTreeProcessComponentPair_correctedRealizedRight_eq
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).realizedRight
        (determinantCorrectedRealization d hd)
        (measurable_determinantCorrectedRealization d hd) =
      specialOrthogonalHaarAmbient d hd := by
  rw [← MatchedComponentPair.realizedRight_map_determinantCorrection
    d hd (orderedTreeProcessComponentPair d m hd T A x)]
  rw [orderedTreeProcessComponentPair_realizedRight_eq_haar
    d m hd hm T A x]
  exact orthogonalHaar_map_determinantCorrection d hd

/-- Conditional on the sharp one-tree component contraction, determinant
correction leaves the varying-tree normalized rate unchanged. -/
theorem determinantCorrectedOrderedTree_normalized_rate_bound_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  rw [← orderedTreeProcessComponentPair_correctedRealizedLeft_eq
      d m (by omega) T A x,
    ← orderedTreeProcessComponentPair_correctedRealizedRight_eq
      d m (by omega) hm T A x]
  calc
    normalizedWasserstein 2 (d + 1)
        ((orderedTreeProcessComponentPair d m (by omega) T A x).realizedLeft
          (determinantCorrectedRealization d (by omega))
          (measurable_determinantCorrectedRealization d (by omega)))
        ((orderedTreeProcessComponentPair d m (by omega) T A x).realizedRight
          (determinantCorrectedRealization d (by omega))
          (measurable_determinantCorrectedRealization d (by omega))) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (orderedTreeProcessComponentPair d m (by omega) T A x).wasserstein :=
      normalizedWasserstein_determinantCorrectedRealization_le
        d (by omega) _
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (orderedTreeProcessComponentPair_wasserstein_le
          d m (by omega) T A x hcontract) bot_le
    _ = ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
      rw [ENNReal.coe_nnreal_eq, coe_contractionRateNNReal]
      rw [← ENNReal.ofReal_pow (contractionRate_nonneg (d + 1)) m]
      rw [show ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
          (ENNReal.ofReal (contractionRate (d + 1) ^ m) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) =
          (ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) *
              ENNReal.ofReal (contractionRate (d + 1) ^ m) by ac_rfl]
      rw [← ENNReal.ofReal_mul (normalizedComparisonFactor_nonneg (d + 1))]
      rw [comparison_mul_intrinsicDiameterBound]
      rw [ENNReal.ofReal_mul (diameterConstant_nonneg (d + 1))]

theorem determinantCorrectedOrderedTree_normalized_exponential_bound_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  exact (determinantCorrectedOrderedTree_normalized_rate_bound_of_contraction
    d m hd hm T A x hcontract).trans
      (ENNReal.ofReal_le_ofReal
        (diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)))

theorem determinantCorrectedOrderedTree_normalized_upper_min_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) _
  · exact determinantCorrectedOrderedTree_normalized_rate_bound_of_contraction
      d m hd hm T A x hcontract

theorem determinantCorrectedOrderedTree_normalized_upper_min_exp_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) _
  · exact
      determinantCorrectedOrderedTree_normalized_exponential_bound_of_contraction
        d m hd hm T A x hcontract

/-- Unconditional sharp normalized rate for the corrected varying-tree
sampler. -/
theorem determinantCorrectedOrderedTree_normalized_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  apply determinantCorrectedOrderedTree_normalized_rate_bound_of_contraction
    d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem determinantCorrectedOrderedTree_normalized_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  apply
    determinantCorrectedOrderedTree_normalized_exponential_bound_of_contraction
      d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem determinantCorrectedOrderedTree_normalized_upper_min_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply determinantCorrectedOrderedTree_normalized_upper_min_of_contraction
    d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem determinantCorrectedOrderedTree_normalized_upper_min_exp_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply
    determinantCorrectedOrderedTree_normalized_upper_min_exp_of_contraction
      d m hd hm T A x
  intro S
  exact correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    d hd S

theorem determinantCorrectedOrderedTree_frobenius_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedOrderedTreeProcessLaw
            d m (by omega) T A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (determinantCorrectedOrderedTree_normalized_rate_bound_unconditional
          d m hd hm T A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc,
        sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

theorem determinantCorrectedOrderedTree_frobenius_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedOrderedTreeProcessLaw
            d m (by omega) T A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (determinantCorrectedOrderedTree_normalized_exponential_bound_unconditional
          d m hd hm T A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- The four determinant-corrected varying-tree upper inequalities in the
manuscript, with the local contraction theorem fully discharged. -/
theorem determinantCorrectedOrderedTree_manuscript_wasserstein_upper_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m))) ∧
    (min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))))) ∧
    (frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨determinantCorrectedOrderedTree_normalized_upper_min_unconditional
      d m hd hm T A x, ?_,
    determinantCorrectedOrderedTree_frobenius_rate_bound_unconditional
      d m hd hm T A x,
    determinantCorrectedOrderedTree_frobenius_exponential_bound_unconditional
      d m hd hm T A x⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

/-! ## Explicit finite-dimensional lower bound -/

/-- Determinant correction preserves the sharp ordered-tree entropy lower
bound, with conditional determinant-one Haar as target. -/
theorem determinantCorrectedOrderedTree_explicitLowerBound_succ
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
      normalizedWasserstein p (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedOrderedTreeProcessSupport_cover_one_div_four
      (d := d) (by omega) hm T A x
  have hcard : Z.card ≤ supportCoverCard (d + 1) m := by
    simpa [supportCoverCard] using hZcard
  have hRlt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hball : ∀ z ∈ Z,
      (specialOrthogonalHaarAmbient d (by omega) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (haarBallConstant (d + 1)) := by
    intro z hz
    have hzdet : z.1.det = 1 := by
      obtain ⟨U, _hU, rfl⟩ := hZS z hz
      exact determinantCorrection_det d (by omega) U
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet (by norm_num) hRlt (by norm_num) (by norm_num)
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := determinantCorrectedOrderedTreeProcessLaw
      d m (by omega) T A x)
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_determinantCorrectedOrderedTreeProcessSupport
      d m (by omega) T A x)
    (determinantCorrectedOrderedTreeProcessLaw_support_eq_one
      d m (by omega) T A x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    hnet hball hp
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hprod :
      (Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1)) ≤
        (supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1)) :=
    mul_le_mul_of_nonneg_right hcardENN (by positivity)
  have hmin :
      min 1 ((Z.card : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) ≤
      min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) :=
    min_le_min_left 1 hprod
  have hq : ENNReal.ofReal (1 - separationError (d + 1) m) ≤
      1 - min 1 ((Z.card : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) := by
    calc
      ENNReal.ofReal (1 - separationError (d + 1) m) =
          1 - ENNReal.ofReal (separationError (d + 1) m) := by
        rw [ENNReal.ofReal_sub 1
          (separationError_mem_unitInterval (d + 1) m).1]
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
    _ ≤ normalizedWasserstein p (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
      rw [← normalized_quarter_scale_cancel (d + 1) (by omega)]
      exact hsep

/-- Real-exponent form of the corrected ordered-tree lower bound, matching
the manuscript quantifier `p ≥ 1`. -/
theorem determinantCorrectedOrderedTree_explicitLowerBound_realExponent_succ
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      normalizedWassersteinReal p (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedOrderedTreeProcessSupport_cover_one_div_four
      (d := d) (by omega) hm T A x
  have hcard : Z.card ≤ supportCoverCard (d + 1) m := by
    simpa [supportCoverCard] using hZcard
  have hRlt : (1 / 2 : ℝ) < Real.sqrt 2 := by
    have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 :=
      Real.sq_sqrt (by norm_num)
    have hsqrt0 : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
    nlinarith
  have hball : ∀ z ∈ Z,
      (specialOrthogonalHaarAmbient d (by omega) :
        Measure (OrthogonalMatrix (d + 1)))
          (normalizedBallEvent z (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (haarBallConstant (d + 1)) := by
    intro z hz
    have hzdet : z.1.det = 1 := by
      obtain ⟨U, _hU, rfl⟩ := hZS z hz
      exact determinantCorrection_det d (by omega) U
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet (by norm_num) hRlt (by norm_num) (by norm_num)
  have hsep := normalizedFiniteNetSeparationReal (n := d + 1) (by omega)
    (source := determinantCorrectedOrderedTreeProcessLaw
      d m (by omega) T A x)
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_determinantCorrectedOrderedTreeProcessSupport
      d m (by omega) T A x)
    (determinantCorrectedOrderedTreeProcessLaw_support_eq_one
      d m (by omega) T A x)
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 1 / 2)
    hnet hball (lt_of_lt_of_le zero_lt_one hp)
  have hcardENN : (Z.card : ℝ≥0∞) ≤
      (supportCoverCard (d + 1) m : ℝ≥0∞) := by
    exact_mod_cast hcard
  have hprod :
      (Z.card : ℝ≥0∞) * ENNReal.ofReal (haarBallConstant (d + 1)) ≤
        (supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1)) :=
    mul_le_mul_of_nonneg_right hcardENN (by positivity)
  have hmin :
      min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) ≤
        min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
    min_le_min_left 1 hprod
  have hq : ENNReal.ofReal (1 - separationError (d + 1) m) ≤
      1 - min 1 ((Z.card : ℝ≥0∞) *
        ENNReal.ofReal (haarBallConstant (d + 1))) := by
    calc
      ENNReal.ofReal (1 - separationError (d + 1) m) =
          1 - ENNReal.ofReal (separationError (d + 1) m) := by
        rw [ENNReal.ofReal_sub 1
          (separationError_mem_unitInterval (d + 1) m).1]
        norm_num
      _ = 1 - min 1 ((supportCoverCard (d + 1) m : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) := by
        rw [ofReal_separationError]
      _ ≤ 1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1))) :=
        tsub_le_tsub_left hmin 1
  have hroot := ENNReal.rpow_le_rpow hq
    (inv_nonneg.2 (lt_of_lt_of_le zero_lt_one hp).le)
  calc
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      ENNReal.ofReal (1 / 4 : ℝ) *
        (1 - min 1 ((Z.card : ℝ≥0∞) *
          ENNReal.ofReal (haarBallConstant (d + 1)))) ^ p⁻¹ :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ normalizedWassersteinReal p (d + 1)
        (determinantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
      norm_num at hsep ⊢
      exact hsep

/-! ## Strong sublinear-depth lower bound -/

theorem determinantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_eventually
    {m : ℕ → ℕ} (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ∀ᶠ d : ℕ in atTop,
      strongLowerWitness m r d ≤
        normalizedWasserstein 1 (d + 1)
          (determinantCorrectedOrderedTreeProcessLawAllDimensions
            d (m d) (T d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d) := by
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hdpos] with d hd
  rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq
      d (m d) (by omega),
    specialOrthogonalHaarAmbientAllDimensions_eq d (by omega)]
  let delta := strongLowerDelta r
  let R := strongLowerRadius r
  let a := strongLowerCap r
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedOrderedTreeProcessSupport_cover
      (d := d) (by omega) (hmpos d) (strongLowerDelta_pos hr)
      (T d) (A d) (x d)
  have hR0 : 0 < R := strongLowerRadius_pos hr0
  have hRlt : R < Real.sqrt 2 := strongLowerRadius_lt_sqrt_two hr
  have ha0 : 0 < a := strongLowerCap_pos hr0 hr
  have haR : a < 1 - R ^ 2 / 2 :=
    strongLowerCap_lt_traceThreshold hr0 hr
  let B := haarSmallBallBound (d + 1) R a
  have hball : ∀ z ∈ Z,
      (specialOrthogonalHaarAmbient d (by omega) :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent z R) ≤ B := by
    intro z hz
    have hzdet : z.1.det = 1 := by
      obtain ⟨U, _hU, rfl⟩ := hZS z hz
      exact determinantCorrection_det d (by omega) U
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet hR0 hRlt ha0 haR
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := determinantCorrectedOrderedTreeProcessLaw
      d (m d) (by omega) (T d) (A d) (x d))
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_determinantCorrectedOrderedTreeProcessSupport
      d (m d) (by omega) (T d) (A d) (x d))
    (determinantCorrectedOrderedTreeProcessLaw_support_eq_one
      d (m d) (by omega) (T d) (A d) (x d))
    (strongLowerDelta_pos hr).le
    (show delta < R by
      dsimp [delta, R]
      rw [strongLowerRadius, add_comm]
      linarith)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1)
          (determinantCorrectedOrderedTreeProcessLaw
            d (m d) (by omega) (T d) (A d) (x d))
          (specialOrthogonalHaarAmbient d (by omega)) := by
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
  exact (mul_le_mul_of_nonneg_left
    (tsub_le_tsub_left hmin 1) bot_le).trans hsep'

theorem determinantCorrectedOrderedTree_strongLower_wasserstein_one_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (determinantCorrectedOrderedTreeProcessLawAllDimensions
          d (m d) (T d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hqtop : q ≠ ∞ := ne_top_of_lt hq
    have htargetTop : ENNReal.ofReal (Real.sqrt 2) ≠ ∞ :=
      ENNReal.ofReal_ne_top
    have hqreal : q.toReal < Real.sqrt 2 := by
      rw [← ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)]
      exact (ENNReal.toReal_lt_toReal hqtop htargetTop).2 hq
    let r : ℝ := (q.toReal + Real.sqrt 2) / 2
    have hr0 : 0 < r := by
      dsimp [r]
      have hsqrt : 0 < Real.sqrt (2 : ℝ) :=
        Real.sqrt_pos.2 (by norm_num)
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
    have hsep :=
      determinantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_eventually
        hmpos T A x hr0 hr
    filter_upwards [hqlower, hsep] with d hd hle
    exact hd.trans_le hle
  · intro q hq
    have hupper : ∀ d : ℕ,
        normalizedWasserstein 1 (d + 1)
          (determinantCorrectedOrderedTreeProcessLawAllDimensions
            d (m d) (T d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d) ≤
        ENNReal.ofReal (Real.sqrt 2) := by
      intro d
      by_cases hd : 1 ≤ d
      · rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq
            d (m d) hd,
          specialOrthogonalHaarAmbientAllDimensions_eq d hd]
        exact (normalizedWasserstein_one_le_two _ _).trans
          (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
            d hd _)
      · simp only [determinantCorrectedOrderedTreeProcessLawAllDimensions,
          specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
        exact (normalizedWasserstein_one_le_two _ _).trans
          (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two (by omega) _)
    filter_upwards [] with d
    exact (hupper d).trans_lt hq

theorem determinantCorrectedOrderedTree_strongLower_wasserstein_two_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (determinantCorrectedOrderedTreeProcessLawAllDimensions
          d (m d) (T d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hW1 :=
      determinantCorrectedOrderedTree_strongLower_wasserstein_one_tendsto
        hdepth hmpos T A x
    have hqW1 := hW1.eventually_const_lt hq
    filter_upwards [hqW1] with d hd
    exact hd.trans_le (normalizedWasserstein_one_le_two _ _)
  · intro q hq
    filter_upwards [] with d
    by_cases hd : 1 ≤ d
    · rw [determinantCorrectedOrderedTreeProcessLawAllDimensions_eq
          d (m d) hd,
        specialOrthogonalHaarAmbientAllDimensions_eq d hd]
      exact (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
        d hd _).trans_lt hq
    · simp only [determinantCorrectedOrderedTreeProcessLawAllDimensions,
        specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
      exact (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
        (by omega) _).trans_lt hq

/-- The determinant-corrected ordered-tree strong lower bounds, packaged. -/
theorem determinantCorrectedOrderedTree_sublinearDepth_obstruction
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (determinantCorrectedOrderedTreeProcessLawAllDimensions
          d (m d) (T d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) ∧
      Tendsto (fun d : ℕ ↦
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedOrderedTreeProcessLawAllDimensions
            d (m d) (T d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) :=
  ⟨determinantCorrectedOrderedTree_strongLower_wasserstein_one_tendsto
      hdepth hmpos T A x,
    determinantCorrectedOrderedTree_strongLower_wasserstein_two_tendsto
      hdepth hmpos T A x⟩

/-! ## Total-variation singularity -/

/-- A compact envelope containing the corrected ordered-tree range. -/
def determinantCorrectionOrderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  orderedTreeProcessSupport d m T A x ∪
    (fun U ↦ componentParityReflection d hd true * U) ''
      orderedTreeProcessSupport d m T A x

theorem isCompact_determinantCorrectionOrderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact
      (determinantCorrectionOrderedTreeSupportEnvelope d m hd T A x) := by
  apply (isCompact_orderedTreeProcessSupport d m T A x).union
  exact (isCompact_orderedTreeProcessSupport d m T A x).image
    (continuous_const.mul continuous_id)

theorem measurableSet_determinantCorrectionOrderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet
      (determinantCorrectionOrderedTreeSupportEnvelope d m hd T A x) :=
  (isCompact_determinantCorrectionOrderedTreeSupportEnvelope
    d m hd T A x).isClosed.measurableSet

theorem determinantCorrection_mem_orderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x U : OrthogonalMatrix (d + 1))
    (hU : U ∈ orderedTreeProcessSupport d m T A x) :
    determinantCorrection d hd U ∈
      determinantCorrectionOrderedTreeSupportEnvelope d m hd T A x := by
  cases hparity : orthogonalMatrixParity U with
  | false =>
      left
      simpa [determinantCorrection, hparity] using hU
  | true =>
      right
      exact ⟨U, hU, by simp [determinantCorrection, hparity]⟩

theorem determinantCorrectedOrderedTreeProcessLaw_supportEnvelope_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedOrderedTreeProcessLaw d m hd T A x :
      Measure (OrthogonalMatrix (d + 1)))
        (determinantCorrectionOrderedTreeSupportEnvelope d m hd T A x) = 1 := by
  rw [determinantCorrectedOrderedTreeProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_determinantCorrection d hd)
      (measurableSet_determinantCorrectionOrderedTreeSupportEnvelope
        d m hd T A x)]
  apply le_antisymm prob_le_one
  rw [← orderedTreeProcessLaw_support_eq_one d m T A x]
  apply measure_mono
  intro U hU
  exact determinantCorrection_mem_orderedTreeSupportEnvelope
    d m hd T A x U hU

theorem orthogonalHaar_orderedTreeSupportEnvelope_eq_zero
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1)))
        (determinantCorrectionOrderedTreeSupportEnvelope d m hd T A x) = 0 := by
  have hnull := haarProbability_orderedTreeProcessSupport_eq_zero
    d m (by omega) T A x hdim
  unfold determinantCorrectionOrderedTreeSupportEnvelope
  rw [measure_union_null hnull]
  exact orthogonalHaar_image_mul_left_eq_zero
    (componentParityReflection d hd true)
    (orderedTreeProcessSupport d m T A x) hnull

/-- Dimension-form determinant-corrected ordered-tree singularity. -/
theorem determinantCorrectedOrderedTreeProcessLaw_totalVariation_eq_one_of_dimension
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    totalVariationDistance
        (determinantCorrectedOrderedTreeProcessLaw d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) = 1 := by
  let E := determinantCorrectionOrderedTreeSupportEnvelope d m hd T A x
  have hfull : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) E = 0 :=
    orthogonalHaar_orderedTreeSupportEnvelope_eq_zero
      d m hd T A x hdim
  have htarget : (specialOrthogonalHaarAmbient d hd :
      Measure (OrthogonalMatrix (d + 1))) E = 0 :=
    (specialOrthogonalHaarAmbient_absolutelyContinuous d hd) hfull
  exact totalVariationDistance_eq_one_of_full_null _ _
    (measurableSet_determinantCorrectionOrderedTreeSupportEnvelope
      d m hd T A x)
    (determinantCorrectedOrderedTreeProcessLaw_supportEnvelope_eq_one
      d m hd T A x)
    htarget

/-- If `2m < d+1`, the corrected ordered-tree law and `SO(d+1)` Haar are
mutually singular in total variation. -/
theorem determinantCorrectedOrderedTreeProcessLaw_totalVariation_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hm : 2 * m < d + 1) :
    totalVariationDistance
        (determinantCorrectedOrderedTreeProcessLaw d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) = 1 := by
  apply
    determinantCorrectedOrderedTreeProcessLaw_totalVariation_eq_one_of_dimension
  rw [orthogonalGroupDimension_succ]
  have heven : 2 ∣ (d + 1) * d := by
    simpa [mul_comm] using
      (even_iff_two_dvd.mp (Nat.even_mul_succ_self d))
  have hcastdim : (↑((d + 1) * d / 2) : ℝ) =
      (d + 1 : ℝ) * d / 2 := by
    rw [Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul]
    norm_num [Nat.cast_add]
  have hmR : (2 : ℝ) * m < d + 1 := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : (↑(m * d) : ℝ) <
      (↑((d + 1) * d / 2) : ℝ) := by
    rw [hcastdim, Nat.cast_mul]
    nlinarith
  exact_mod_cast hreal

/-! ## Exact dimension two -/

/-- There is only one ordered rooted tree on two vertices. -/
theorem orderedRootedTree_one_eq_path (T : OrderedRootedTree 1) :
    T = pathOrderedRootedTree 1 := by
  cases T with
  | mk parent hparent =>
      congr
      funext k
      apply Fin.ext
      have hp := hparent k
      change (parent k).val = k.val
      have hk := k.isLt
      omega

theorem orderedTreeProcessOutput_one_eq_processOutput
    (m : ℕ) (T : Fin m → OrderedRootedTree 1)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) (omega : ProcessRandomness 1 m) :
    orderedTreeProcessOutput 1 m T A x omega = processOutput 1 m A x omega := by
  have hT : T = fun _ ↦ pathOrderedRootedTree 1 := by
    funext t
    exact orderedRootedTree_one_eq_path (T t)
  subst T
  unfold orderedTreeProcessOutput processOutput orderedTreeSweepFactor sweepFactor
  simp only [pathOrderedRootedTree_sweep]

theorem orderedTreeProcessLaw_one_eq_processLaw
    (m : ℕ) (T : Fin m → OrderedRootedTree 1)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) :
    orderedTreeProcessLaw 1 m T A x = processLaw 1 m A x := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [orderedTreeProcessLaw, processLaw,
    ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall
    (orderedTreeProcessOutput_one_eq_processOutput m T A x)

/-- After one ordered-tree sweep in dimension two, the law is exactly Haar. -/
theorem orderedTreeProcessLaw_one_eq_haarProbability
    (m : ℕ) (hm : 1 ≤ m) (T : Fin m → OrderedRootedTree 1)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) :
    orderedTreeProcessLaw 1 m T A x =
      haarProbability (OrthogonalMatrix 2) := by
  rw [orderedTreeProcessLaw_one_eq_processLaw]
  exact processLaw_one_eq_haarProbability m hm A x

/-- The corrected dimension-two ordered-tree sampler is exactly Haar on
`SO(2)` after one sweep. -/
theorem determinantCorrectedOrderedTreeProcessLaw_one_eq_specialOrthogonalHaar
    (m : ℕ) (hm : 1 ≤ m) (T : Fin m → OrderedRootedTree 1)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) :
    determinantCorrectedOrderedTreeProcessLaw 1 m (by omega) T A x =
      specialOrthogonalHaarAmbient 1 (by omega) := by
  unfold determinantCorrectedOrderedTreeProcessLaw
  simpa only [orderedTreeProcessLaw_one_eq_haarProbability m hm T A x] using
    (orthogonalHaar_map_determinantCorrection 1 (by omega))

end

end RotationMixing

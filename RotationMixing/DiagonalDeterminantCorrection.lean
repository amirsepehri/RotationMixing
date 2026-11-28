import RotationMixing.OrderedTreeExtensions
import RotationMixing.DeterminantCorrectedMixingTimes

/-!
# The manuscript's literal diagonal determinant correction

The component machinery uses a transposition matrix internally to encode the
two components of the orthogonal group.  The manuscript instead specifies
the left correction

`C(U) = J_(det U) U`, with `J_- = diag(-1,1,...,1)`.

This file keeps the internal encoding unchanged and exposes the literal
diagonal correction and its sampler laws.
-/

open Matrix MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

namespace RotationMixing

noncomputable section

/-! ## The literal matrices `J_+` and `J_-` -/

/-- The manuscript's `J_- = diag(-1,1,...,1)`. -/
def manuscriptOddReflection (d : ℕ) : OrthogonalMatrix (d + 1) :=
  coordinateReflection (componentFirstIndex d)

/-- Entrywise identification of the manuscript's odd reflection. -/
@[simp] theorem manuscriptOddReflection_apply (d : ℕ)
    (i j : Fin (d + 1)) :
    (manuscriptOddReflection d).1 i j =
      if i = j then (if i = componentFirstIndex d then -1 else 1) else 0 := by
  simp [manuscriptOddReflection, coordinateReflection, Matrix.diagonal_apply]

/-- The same entry formula with the distinguished coordinate written
literally as coordinate `0`. -/
@[simp] theorem manuscriptOddReflection_apply_zero (d : ℕ)
    (i j : Fin (d + 1)) :
    (manuscriptOddReflection d).1 i j =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
  rw [manuscriptOddReflection_apply]
  rfl

@[simp] theorem manuscriptOddReflection_det (d : ℕ) :
    (manuscriptOddReflection d).1.det = -1 := by
  exact coordinateReflection_det (componentFirstIndex d)

/-- `J_+ = I` and `J_- = diag(-1,1,...,1)`, indexed by determinant parity. -/
def manuscriptParityReflection (d : ℕ) (odd : Bool) :
    OrthogonalMatrix (d + 1) :=
  if odd then manuscriptOddReflection d else 1

@[simp] theorem manuscriptParityReflection_false (d : ℕ) :
    manuscriptParityReflection d false = 1 := by
  simp [manuscriptParityReflection]

@[simp] theorem manuscriptParityReflection_true (d : ℕ) :
    manuscriptParityReflection d true = manuscriptOddReflection d := by
  simp [manuscriptParityReflection]

@[simp] theorem manuscriptParityReflection_det (d : ℕ) (odd : Bool) :
    (manuscriptParityReflection d odd).1.det = componentParitySign odd := by
  cases odd <;> simp [manuscriptParityReflection, componentParitySign]

@[simp] theorem manuscriptParityReflection_sq (d : ℕ) (odd : Bool) :
    manuscriptParityReflection d odd * manuscriptParityReflection d odd = 1 := by
  cases odd
  · simp
  · rw [manuscriptParityReflection_true]
    apply Subtype.ext
    have horth := (manuscriptOddReflection d).2
    rw [Matrix.mem_orthogonalGroup_iff] at horth
    have hsymm : (manuscriptOddReflection d).1ᵀ =
        (manuscriptOddReflection d).1 := by
      simp [manuscriptOddReflection, coordinateReflection]
    change (manuscriptOddReflection d).1 *
      (manuscriptOddReflection d).1 = (1 : Mat (d + 1))
    simpa only [hsymm] using horth

/-! ## Literal determinant correction and process laws -/

/-- The correction map appearing literally in equation `(correction)` of the
manuscript.  The proof argument records that the matrix order is at least two,
as in the public corrected-sampler API. -/
def manuscriptDeterminantCorrection (d : ℕ) (_hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) : OrthogonalMatrix (d + 1) :=
  manuscriptParityReflection d (orthogonalMatrixParity U) * U

@[simp] theorem manuscriptDeterminantCorrection_val (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrection d hd U).1 =
      (manuscriptParityReflection d (orthogonalMatrixParity U)).1 * U.1 :=
  rfl

@[simp] theorem manuscriptDeterminantCorrection_det (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrection d hd U).1.det = 1 := by
  rw [manuscriptDeterminantCorrection_val, Matrix.det_mul,
    manuscriptParityReflection_det,
    componentParitySign_orthogonalMatrixParity]
  exact orthogonalMatrix_det_mul_self U

theorem measurable_manuscriptDeterminantCorrection (d : ℕ) (hd : 1 ≤ d) :
    Measurable (manuscriptDeterminantCorrection d hd) := by
  unfold manuscriptDeterminantCorrection
  have hreflection : Measurable (manuscriptParityReflection d) :=
    Measurable.of_discrete
  exact (hreflection.comp
    (measurable_orthogonalMatrixParity (d + 1))).mul measurable_id

theorem continuous_manuscriptDeterminantCorrection (d : ℕ) (hd : 1 ≤ d) :
    Continuous (manuscriptDeterminantCorrection d hd) := by
  rw [show manuscriptDeterminantCorrection d hd =
      fun U : OrthogonalMatrix (d + 1) ↦
        if U.1.det = -1 then manuscriptParityReflection d true * U
        else manuscriptParityReflection d false * U by
    funext U
    unfold manuscriptDeterminantCorrection orthogonalMatrixParity
    split_ifs <;> rfl]
  let s : Set (OrthogonalMatrix (d + 1)) := {U | U.1.det = -1}
  have hs : IsClopen s := isClopen_orthogonalMatrix_det_eq_neg_one (d + 1)
  refine continuous_if (fun U hU ↦ ?_)
    (continuous_const.mul continuous_id).continuousOn
    (continuous_const.mul continuous_id).continuousOn
  rw [show frontier s = ∅ from hs.frontier_eq] at hU
  exact hU.elim

/-- The literal determinant-corrected path-sampler law. -/
def manuscriptDeterminantCorrectedProcessLaw
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (processLaw d m A x).map
    (measurable_manuscriptDeterminantCorrection d hd).aemeasurable

/-- The literal determinant-corrected varying ordered-tree law. -/
def manuscriptDeterminantCorrectedOrderedTreeProcessLaw
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (orderedTreeProcessLaw d m T A x).map
    (measurable_manuscriptDeterminantCorrection d hd).aemeasurable

theorem manuscriptDeterminantCorrectedProcessLaw_det_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedProcessLaw d m hd A x :
      Measure (OrthogonalMatrix (d + 1))) {U | U.1.det = 1} = 1 := by
  rw [manuscriptDeterminantCorrectedProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_manuscriptDeterminantCorrection d hd)]
  · rw [show manuscriptDeterminantCorrection d hd ⁻¹' {U | U.1.det = 1} =
        Set.univ by
      ext U
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact manuscriptDeterminantCorrection_det d hd U]
    exact measure_univ
  · exact isClosed_eq continuous_subtype_val.matrix_det
      continuous_const |>.measurableSet

/-! ## Label-aware realization and Haar pushforward -/

theorem orthogonalMatrixParity_manuscriptDecode
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    orthogonalMatrixParity
        (componentParityDecodeRealization d hd sigma U) = sigma :=
  orthogonalMatrixParity_componentParityDecodeRealization d hd sigma U

theorem manuscriptDeterminantCorrection_componentParityDecodeRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    manuscriptDeterminantCorrection d hd
        (componentParityDecodeRealization d hd sigma U) =
      manuscriptParityReflection d sigma *
        componentParityDecodeRealization d hd sigma U := by
  rw [manuscriptDeterminantCorrection,
    orthogonalMatrixParity_componentParityDecodeRealization]

/-- Literal correction, retaining the internal determinant label used by
the matched-component coupling. -/
def manuscriptDeterminantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    OrthogonalMatrix (d + 1) :=
  manuscriptDeterminantCorrection d hd
    (componentParityDecodeRealization d hd sigma U)

theorem measurable_manuscriptDeterminantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    Measurable (manuscriptDeterminantCorrectedRealization d hd sigma) :=
  (measurable_manuscriptDeterminantCorrection d hd).comp
    (measurable_componentParityDecodeRealization d hd sigma)

@[simp] theorem manuscriptDeterminantCorrectedRealization_det
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    (manuscriptDeterminantCorrectedRealization d hd sigma U).1.det = 1 :=
  manuscriptDeterminantCorrection_det d hd _

theorem edist_manuscriptDeterminantCorrection_eq_of_parity_eq
    (d : ℕ) (hd : 1 ≤ d) (U V : OrthogonalMatrix (d + 1))
    (hparity : orthogonalMatrixParity U = orthogonalMatrixParity V) :
    edist (manuscriptDeterminantCorrection d hd U)
        (manuscriptDeterminantCorrection d hd V) = edist U V := by
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal
      (frobeniusDistance (manuscriptDeterminantCorrection d hd U)
        (manuscriptDeterminantCorrection d hd V)) =
    ENNReal.ofReal (frobeniusDistance U V)
  unfold manuscriptDeterminantCorrection
  rw [hparity, frobeniusDistance_mul_left]

theorem normalizedDistance_manuscriptDeterminantCorrection_eq_of_parity_eq
    (d : ℕ) (hd : 1 ≤ d) (U V : OrthogonalMatrix (d + 1))
    (hparity : orthogonalMatrixParity U = orthogonalMatrixParity V) :
    normalizedDistance (manuscriptDeterminantCorrection d hd U)
        (manuscriptDeterminantCorrection d hd V) =
      normalizedDistance U V := by
  unfold normalizedDistance manuscriptDeterminantCorrection
  rw [hparity, frobeniusDistance_mul_left]

theorem edist_manuscriptDeterminantCorrectedRealization_le
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    edist (manuscriptDeterminantCorrectedRealization d hd sigma U)
        (manuscriptDeterminantCorrectedRealization d hd sigma V) ≤
      (sqrtTwoNNReal : ℝ≥0∞) * edist U V := by
  rw [manuscriptDeterminantCorrectedRealization,
    manuscriptDeterminantCorrectedRealization,
    edist_manuscriptDeterminantCorrection_eq_of_parity_eq d hd _ _
      (by rw [orthogonalMatrixParity_componentParityDecodeRealization,
        orthogonalMatrixParity_componentParityDecodeRealization])]
  exact edist_componentParityDecodeRealization_le d hd sigma U V

theorem manuscriptDeterminantCorrectedRealization_eq_componentSandwich
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    manuscriptDeterminantCorrectedRealization d hd sigma U =
      (componentSandwich
        (manuscriptParityReflection d sigma)
        (componentParityReflection d hd sigma)
        (by
          rw [manuscriptParityReflection_det,
            componentParityReflection_det]
          cases sigma <;> norm_num [componentParitySign]) U).1 := by
  rw [manuscriptDeterminantCorrectedRealization,
    manuscriptDeterminantCorrection_componentParityDecodeRealization]
  apply Subtype.ext
  change
    (manuscriptParityReflection d sigma).1 *
        (U.1.1 * (componentParityReflection d hd sigma).1) =
      ((manuscriptParityReflection d sigma).1 * U.1.1) *
        (componentParityReflection d hd sigma).1
  rw [Matrix.mul_assoc]

theorem componentHaar_map_manuscriptDeterminantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    (haarProbability (OrthogonalDetComponent (d + 1) 1)).map
        (measurable_manuscriptDeterminantCorrectedRealization
          d hd sigma).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  let D := manuscriptParityReflection d sigma
  let J := componentParityReflection d hd sigma
  have hdet : D.1.det * J.1.det = 1 := by
    dsimp [D, J]
    rw [manuscriptParityReflection_det, componentParityReflection_det]
    cases sigma <;> norm_num [componentParitySign]
  let S : OrthogonalDetComponent (d + 1) 1 →
      OrthogonalDetComponent (d + 1) 1 := componentSandwich D J hdet
  have hS : Measurable S := measurable_componentSandwich D J hdet
  have hfun : manuscriptDeterminantCorrectedRealization d hd sigma =
      componentParityDecodeRealization d hd false ∘ S := by
    funext U
    rw [manuscriptDeterminantCorrectedRealization_eq_componentSandwich]
    dsimp [S, D, J, componentParityDecodeRealization]
    rw [componentParityReflection_false, mul_one]
  have hhaar := congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_sandwich D J hdet)
  simp only [ProbabilityMeasure.toMeasure_map] at hhaar
  apply ProbabilityMeasure.toMeasure_injective
  simp only [specialOrthogonalHaarAmbient, decodedComponentHaar,
    ProbabilityMeasure.toMeasure_map]
  rw [hfun]
  rw [← Measure.map_map
    (measurable_componentParityDecodeRealization d hd false) hS]
  rw [hhaar]

theorem decodedComponentHaar_map_manuscriptDeterminantCorrection
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    (decodedComponentHaar d hd sigma).map
        (measurable_manuscriptDeterminantCorrection d hd).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [decodedComponentHaar, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_manuscriptDeterminantCorrection d hd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  change Measure.map
      (manuscriptDeterminantCorrectedRealization d hd sigma)
      (haarProbability (OrthogonalDetComponent (d + 1) 1) :
        Measure (OrthogonalDetComponent (d + 1) 1)) = _
  exact congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_manuscriptDeterminantCorrectedRealization d hd sigma)

/-- The exact manuscript identity `C_# H_n = H_{n,+}` for its diagonal
correction. -/
theorem orthogonalHaar_map_manuscriptDeterminantCorrection
    (d : ℕ) (hd : 1 ≤ d) :
    (haarProbability (OrthogonalMatrix (d + 1))).map
        (measurable_manuscriptDeterminantCorrection d hd).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  rw [← orthogonalHaarFromComponents_eq_haar d hd]
  rw [orthogonalHaarFromComponents,
    probabilityMixture_map ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum (decodedComponentHaar d hd)
      (measurable_manuscriptDeterminantCorrection d hd)]
  rw [show (fun sigma ↦
      (decodedComponentHaar d hd sigma).map
        (measurable_manuscriptDeterminantCorrection d hd).aemeasurable) =
      fun _ ↦ specialOrthogonalHaarAmbient d hd by
    funext sigma
    exact decodedComponentHaar_map_manuscriptDeterminantCorrection d hd sigma]
  exact probabilityMixture_const ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum (specialOrthogonalHaarAmbient d hd)

/-- Literal diagonal correction in matrix order two is exactly Haar on
`SO(2)` after one or more sweeps. -/
theorem manuscriptDeterminantCorrectedProcessLaw_one_eq_specialOrthogonalHaar
    (m : ℕ) (hm : 1 ≤ m)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) :
    manuscriptDeterminantCorrectedProcessLaw 1 m (by omega) A x =
      specialOrthogonalHaarAmbient 1 (by omega) := by
  unfold manuscriptDeterminantCorrectedProcessLaw
  simpa only [processLaw_one_eq_haarProbability m hm A x] using
    (orthogonalHaar_map_manuscriptDeterminantCorrection 1 (by omega))

/-! ## Matched-component endpoints and the sharp upper bound -/

theorem MatchedComponentPair.realizedLeft_map_manuscriptDeterminantCorrection
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    (L.realizedLeft (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd)).map
        (measurable_manuscriptDeterminantCorrection d hd).aemeasurable =
      L.realizedLeft (manuscriptDeterminantCorrectedRealization d hd)
        (measurable_manuscriptDeterminantCorrectedRealization d hd) := by
  unfold MatchedComponentPair.realizedLeft
  rw [probabilityMixture_map L.weight L.weight_sum _
    (measurable_manuscriptDeterminantCorrection d hd)]
  congr 1
  funext sigma
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_manuscriptDeterminantCorrection d hd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rfl

theorem MatchedComponentPair.realizedRight_map_manuscriptDeterminantCorrection
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    (L.realizedRight (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd)).map
        (measurable_manuscriptDeterminantCorrection d hd).aemeasurable =
      L.realizedRight (manuscriptDeterminantCorrectedRealization d hd)
        (measurable_manuscriptDeterminantCorrectedRealization d hd) := by
  unfold MatchedComponentPair.realizedRight
  rw [probabilityMixture_map L.weight L.weight_sum _
    (measurable_manuscriptDeterminantCorrection d hd)]
  congr 1
  funext sigma
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_manuscriptDeterminantCorrection d hd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rfl

theorem processComponentPair_manuscriptCorrectedRealizedLeft_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).realizedLeft
        (manuscriptDeterminantCorrectedRealization d hd)
        (measurable_manuscriptDeterminantCorrectedRealization d hd) =
      manuscriptDeterminantCorrectedProcessLaw d m hd A x := by
  rw [← MatchedComponentPair.realizedLeft_map_manuscriptDeterminantCorrection
    d hd (processComponentPair d m hd A x)]
  rw [processComponentPair_realizedLeft_eq_processLaw]
  rfl

theorem processComponentPair_manuscriptCorrectedRealizedRight_eq
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).realizedRight
        (manuscriptDeterminantCorrectedRealization d hd)
        (measurable_manuscriptDeterminantCorrectedRealization d hd) =
      specialOrthogonalHaarAmbient d hd := by
  rw [← MatchedComponentPair.realizedRight_map_manuscriptDeterminantCorrection
    d hd (processComponentPair d m hd A x)]
  rw [processComponentPair_realizedRight_eq_haar d m hd hm A x]
  exact orthogonalHaar_map_manuscriptDeterminantCorrection d hd

theorem normalizedWasserstein_manuscriptDeterminantCorrectedRealization_le
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    normalizedWasserstein 2 (d + 1)
        (L.realizedLeft (manuscriptDeterminantCorrectedRealization d hd)
          (measurable_manuscriptDeterminantCorrectedRealization d hd))
        (L.realizedRight (manuscriptDeterminantCorrectedRealization d hd)
          (measurable_manuscriptDeterminantCorrectedRealization d hd)) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) * L.wasserstein := by
  unfold normalizedWasserstein frobeniusWasserstein
  have hrealized :=
    @MatchedComponentPair.wasserstein_realized_le
      (OrthogonalDetComponent (d + 1) 1)
      (OrthogonalMatrix (d + 1))
      (orthogonalDetComponentIntrinsicMetricSpace
        (d + 1) 1).toPseudoMetricSpace.toPseudoEMetricSpace
      (inferInstance : MeasurableSpace (OrthogonalDetComponent (d + 1) 1))
      (orthogonalGroupMetricSpace
        (d + 1)).toPseudoMetricSpace.toPseudoEMetricSpace
      (orthogonalGroupMeasurableSpace (d + 1))
      (inferInstance : BorelSpace (OrthogonalDetComponent (d + 1) 1))
      (inferInstance : SecondCountableTopology
        (OrthogonalDetComponent (d + 1) 1))
      (orthogonalGroupBorelSpace (d + 1))
      (orthogonalGroupSecondCountableTopology (d + 1))
      L (manuscriptDeterminantCorrectedRealization d hd)
      (measurable_manuscriptDeterminantCorrectedRealization d hd)
      sqrtTwoNNReal
      (fun sigma U V ↦
        edist_manuscriptDeterminantCorrectedRealization_le d hd sigma U V)
  calc
    wasserstein 2
          (L.realizedLeft (manuscriptDeterminantCorrectedRealization d hd)
            (measurable_manuscriptDeterminantCorrectedRealization d hd))
          (L.realizedRight (manuscriptDeterminantCorrectedRealization d hd)
            (measurable_manuscriptDeterminantCorrectedRealization d hd)) /
        ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) ≤
      ((sqrtTwoNNReal : ℝ≥0∞) * L.wasserstein) /
        ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) :=
      ENNReal.div_le_div_right hrealized _
    _ = ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        L.wasserstein := by
      have hsqrtn : 0 < Real.sqrt ((d + 1 : ℕ) : ℝ) := by positivity
      rw [ENNReal.coe_nnreal_eq, coe_sqrtTwoNNReal]
      calc
        ENNReal.ofReal (Real.sqrt 2) * L.wasserstein /
            ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) =
          (ENNReal.ofReal (Real.sqrt 2) /
              ENNReal.ofReal (Real.sqrt (d + 1 : ℕ))) *
            L.wasserstein := by simp only [div_eq_mul_inv]; ac_rfl
        _ = ENNReal.ofReal
              (Real.sqrt 2 / Real.sqrt (d + 1 : ℕ)) *
            L.wasserstein := by rw [ENNReal.ofReal_div_of_pos hsqrtn]
        _ = ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            L.wasserstein := by
              congr 2
              rw [normalizedComparisonFactor,
                ← Real.sqrt_div (by positivity)]

theorem manuscriptDeterminantCorrected_normalized_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  rw [← processComponentPair_manuscriptCorrectedRealizedLeft_eq
      d m (by omega) A x,
    ← processComponentPair_manuscriptCorrectedRealizedRight_eq
      d m (by omega) hm A x]
  calc
    normalizedWasserstein 2 (d + 1)
        ((processComponentPair d m (by omega) A x).realizedLeft
          (manuscriptDeterminantCorrectedRealization d (by omega))
          (measurable_manuscriptDeterminantCorrectedRealization
            d (by omega)))
        ((processComponentPair d m (by omega) A x).realizedRight
          (manuscriptDeterminantCorrectedRealization d (by omega))
          (measurable_manuscriptDeterminantCorrectedRealization
            d (by omega))) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (processComponentPair d m (by omega) A x).wasserstein :=
      normalizedWasserstein_manuscriptDeterminantCorrectedRealization_le
        d (by omega) _
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (processComponentPair_wasserstein_le_of d m (by omega) A x
          (correctedComponentParityCouplingKernel_contracts d hd)
          (fun U V ↦ by simpa [intrinsicDiameterBound] using
            (orthogonalDetComponent_edist_le_pi_sqrt_floor U V))) bot_le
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
      rw [← ENNReal.ofReal_mul (normalizedComparisonFactor_nonneg (d + 1)),
        comparison_mul_intrinsicDiameterBound,
        ENNReal.ofReal_mul (diameterConstant_nonneg (d + 1))]

theorem manuscriptDeterminantCorrected_normalized_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
  (manuscriptDeterminantCorrected_normalized_rate_bound_unconditional
    d m hd hm A x).trans (ENNReal.ofReal_le_ofReal
      (diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)))

theorem manuscriptDeterminantCorrected_normalized_upper_min_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) _
  · exact manuscriptDeterminantCorrected_normalized_rate_bound_unconditional
      d m hd hm A x

theorem manuscriptDeterminantCorrected_normalized_upper_min_exp_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) _
  · exact manuscriptDeterminantCorrected_normalized_exponential_bound_unconditional
      d m hd hm A x

theorem manuscriptDeterminantCorrected_frobenius_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (manuscriptDeterminantCorrected_normalized_rate_bound_unconditional
          d m hd hm A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc, sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

theorem manuscriptDeterminantCorrected_frobenius_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (manuscriptDeterminantCorrected_normalized_exponential_bound_unconditional
          d m hd hm A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- The four inequalities in the manuscript upper theorem, now for its
literal diagonal correction. -/
theorem manuscriptDeterminantCorrected_wasserstein_upper_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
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
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨manuscriptDeterminantCorrected_normalized_upper_min_unconditional
      d m hd hm A x, ?_,
    manuscriptDeterminantCorrected_frobenius_rate_bound_unconditional
      d m hd hm A x,
    manuscriptDeterminantCorrected_frobenius_exponential_bound_unconditional
      d m hd hm A x⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

/-! ## Literal corrected support and its unchanged cover -/

def manuscriptDeterminantCorrectedProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  manuscriptDeterminantCorrection d hd '' processSupport d m A x

theorem isCompact_manuscriptDeterminantCorrectedProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact (manuscriptDeterminantCorrectedProcessSupport d m hd A x) :=
  (isCompact_samplerRange d m A x).image
    (continuous_manuscriptDeterminantCorrection d hd)

theorem measurableSet_manuscriptDeterminantCorrectedProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet
      (manuscriptDeterminantCorrectedProcessSupport d m hd A x) :=
  (isCompact_manuscriptDeterminantCorrectedProcessSupport d m hd A x).isClosed.measurableSet

theorem manuscriptDeterminantCorrectedProcessLaw_processSupport_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedProcessLaw d m hd A x :
      Measure (OrthogonalMatrix (d + 1)))
        (manuscriptDeterminantCorrectedProcessSupport d m hd A x) = 1 := by
  rw [manuscriptDeterminantCorrectedProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_manuscriptDeterminantCorrection d hd)
      (measurableSet_manuscriptDeterminantCorrectedProcessSupport
        d m hd A x)]
  apply le_antisymm prob_le_one
  rw [← processLaw_samplerRange_eq_one d m A x]
  apply measure_mono
  intro U hU
  exact ⟨U, hU, rfl⟩

def manuscriptDeterminantCorrectedProcessGridCenters
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Finset (OrthogonalMatrix (d + 1)) := by
  classical
  exact Finset.univ.image (fun g : ProcessGridIndex d m q ↦
    manuscriptDeterminantCorrection d hd (processGridCenter d m q A x g))

theorem card_manuscriptDeterminantCorrectedProcessGridCenters_le
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedProcessGridCenters
      d m q hd A x).card ≤
      Nat.factorial (d + 1) ^ m * q ^ (m * d) := by
  classical
  calc
    (manuscriptDeterminantCorrectedProcessGridCenters
        d m q hd A x).card ≤
        (Finset.univ : Finset (ProcessGridIndex d m q)).card :=
      Finset.card_image_le
    _ = Fintype.card (ProcessGridIndex d m q) := Finset.card_univ
    _ = Nat.factorial (d + 1) ^ m * q ^ (m * d) :=
      card_processGridIndex d m q

theorem manuscriptDeterminantCorrectedProcessGridCenters_isNet
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d) (hq : 0 < q) {C : ℝ}
    (hLip : AdjacentSweepSupLipschitz d C)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∀ y ∈ manuscriptDeterminantCorrectedProcessSupport d m hd A x,
      ∃ z ∈ manuscriptDeterminantCorrectedProcessGridCenters d m q hd A x,
        z ∈ manuscriptDeterminantCorrectedProcessSupport d m hd A x ∧
        normalizedDistance y z ≤ (m : ℝ) * (C * (Real.pi / q)) := by
  classical
  rintro y ⟨y₀, ⟨omega, rfl⟩, rfl⟩
  obtain ⟨g, hcoord, hperm⟩ :=
    exists_processGridRandomness_approx d m q hq omega
  let omega' : ProcessRandomness d m := processGridRandomness d m q g
  let z₀ : OrthogonalMatrix (d + 1) := processGridCenter d m q A x g
  refine ⟨manuscriptDeterminantCorrection d hd z₀, ?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩
  · refine ⟨z₀, ?_, rfl⟩
    exact processGridCenter_mem_support d m q A x g
  · rw [normalizedDistance_manuscriptDeterminantCorrection_eq_of_parity_eq
      d hd]
    · exact normalizedDistance_processOutput_le_of_sup d m hLip A x
        omega omega' hcoord (fun t ↦ (hperm t).symm)
    · exact orthogonalMatrixParity_processOutput_eq_of_permutations_eq
        d m A x omega omega' (fun t ↦ (hperm t).symm)

theorem exists_manuscriptDeterminantCorrectedProcessSupport_cover
    (d : ℕ) (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m *
        coverGridSize m delta ^ (m * d) ∧
      (∀ z ∈ Z, z ∈ manuscriptDeterminantCorrectedProcessSupport
        d m hd A x) ∧
      ∀ y ∈ manuscriptDeterminantCorrectedProcessSupport d m hd A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  classical
  let q := coverGridSize m delta
  have hq : 0 < q := coverGridSize_pos hm hdelta
  let _ : NeZero q := ⟨hq.ne'⟩
  let Z := manuscriptDeterminantCorrectedProcessGridCenters d m q hd A x
  refine ⟨Z,
    card_manuscriptDeterminantCorrectedProcessGridCenters_le
      d m q hd A x, ?_, ?_⟩
  · intro z hz
    dsimp only [Z, manuscriptDeterminantCorrectedProcessGridCenters] at hz
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨processGridCenter d m q A x g,
      processGridCenter_mem_support d m q A x g, rfl⟩
  · intro y hy
    obtain ⟨z, hz, _, hdist⟩ :=
      manuscriptDeterminantCorrectedProcessGridCenters_isNet
        d m q hd hq (adjacentSweepSupLipschitz_sharp d (by omega))
          A x y hy
    exact ⟨z, hz, hdist.trans (coverGridSize_radius_le hm hdelta)⟩

theorem exists_manuscriptDeterminantCorrectedProcessSupport_cover_one_div_four
    (d : ℕ) (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m * (40 * m) ^ (m * d) ∧
      (∀ z ∈ Z, z ∈ manuscriptDeterminantCorrectedProcessSupport
        d m hd A x) ∧
      ∀ y ∈ manuscriptDeterminantCorrectedProcessSupport d m hd A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ (1 / 4 : ℝ) := by
  obtain ⟨Z, hcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedProcessSupport_cover
      d hd hm (by norm_num : (0 : ℝ) < 1 / 4) A x
  refine ⟨Z, hcard.trans ?_, hZS, hnet⟩
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (coverGridSize_one_div_four_le m) (m * d))

/-- The exact real-`p` lower bound for the manuscript's literal correction. -/
theorem manuscriptDeterminantCorrected_explicitLowerBound_realExponent_succ_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      normalizedWassersteinReal p (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedProcessSupport_cover_one_div_four
      d (by omega) hm A x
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
      exact manuscriptDeterminantCorrection_det d (by omega) U
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet (by norm_num) hRlt (by norm_num) (by norm_num)
  have hsep := normalizedFiniteNetSeparationReal (n := d + 1) (by omega)
    (source := manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_manuscriptDeterminantCorrectedProcessSupport
      d m (by omega) A x)
    (manuscriptDeterminantCorrectedProcessLaw_processSupport_eq_one
      d m (by omega) A x)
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
        (manuscriptDeterminantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
      norm_num at hsep ⊢
      exact hsep

/-! ## Strong lower limits -/

def manuscriptDeterminantCorrectedProcessLawAllDimensions
    (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  if hd : 1 ≤ d then manuscriptDeterminantCorrectedProcessLaw d m hd A x
  else processLaw d m A x

theorem manuscriptDeterminantCorrectedProcessLawAllDimensions_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedProcessLawAllDimensions d m A x =
      manuscriptDeterminantCorrectedProcessLaw d m hd A x := by
  simp [manuscriptDeterminantCorrectedProcessLawAllDimensions, hd]

theorem manuscriptDeterminantCorrected_strongLowerWitness_le_wasserstein_one_pointwise
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ENNReal.ofReal r *
        (1 - min 1
          ((strongLowerCoverCard d m (strongLowerDelta r) : ℝ≥0∞) *
            haarSmallBallBound (d + 1)
              (strongLowerRadius r) (strongLowerCap r))) ≤
      normalizedWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedProcessSupport_cover
      d hd hm (strongLowerDelta_pos hr) A x
  apply specialOrthogonal_strongLowerWitness_le_wasserstein_one_of_cover
    d m hd (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
    (manuscriptDeterminantCorrectedProcessSupport d m hd A x)
    (measurableSet_manuscriptDeterminantCorrectedProcessSupport d m hd A x)
    (manuscriptDeterminantCorrectedProcessLaw_processSupport_eq_one
      d m hd A x) Z hr0 hr
  · simpa [strongLowerCoverCard] using hZcard
  · exact hZS
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hz
    exact manuscriptDeterminantCorrection_det d hd U
  · exact hnet

theorem manuscriptDeterminantCorrected_strongLowerWitness_le_wasserstein_one_eventually
    {m : ℕ → ℕ} (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ∀ᶠ d : ℕ in atTop,
      strongLowerWitness m r d ≤
        normalizedWasserstein 1 (d + 1)
          (manuscriptDeterminantCorrectedProcessLawAllDimensions
            d (m d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d) := by
  have hdpos : ∀ᶠ d : ℕ in atTop, 1 ≤ d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ hd⟩
  filter_upwards [hdpos] with d hd
  rw [manuscriptDeterminantCorrectedProcessLawAllDimensions_eq
      d (m d) hd,
    specialOrthogonalHaarAmbientAllDimensions_eq d hd]
  simpa [strongLowerWitness, strongLowerError] using
    (manuscriptDeterminantCorrected_strongLowerWitness_le_wasserstein_one_pointwise
      d (m d) hd (hmpos d) (A d) (x d) hr0 hr)

theorem manuscriptDeterminantCorrected_strongLower_wasserstein_one_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m)
    (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedProcessLawAllDimensions
          d (m d) (A d) (x d))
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
    have hr : r < Real.sqrt 2 := by dsimp [r]; linarith
    have hqr : q < ENNReal.ofReal r := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hqtop]
      dsimp [r]
      linarith
    have hwitness := tendsto_strongLowerWitness hdepth hr0 hr
    have hqlower := hwitness.eventually_const_lt hqr
    have hsep :=
      manuscriptDeterminantCorrected_strongLowerWitness_le_wasserstein_one_eventually
        hmpos A x hr0 hr
    filter_upwards [hqlower, hsep] with d hd hle
    exact hd.trans_le hle
  · intro q hq
    filter_upwards [] with d
    by_cases hd : 1 ≤ d
    · rw [manuscriptDeterminantCorrectedProcessLawAllDimensions_eq
        d (m d) hd,
        specialOrthogonalHaarAmbientAllDimensions_eq d hd]
      exact ((normalizedWasserstein_one_le_two _ _).trans
        (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
          d hd _)).trans_lt hq
    · simp only [manuscriptDeterminantCorrectedProcessLawAllDimensions,
        specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
      exact ((normalizedWasserstein_one_le_two _ _).trans
        (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
          (by omega) _)).trans_lt hq

theorem manuscriptDeterminantCorrected_strongLower_wasserstein_two_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m)
    (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLawAllDimensions
          d (m d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hW1 := manuscriptDeterminantCorrected_strongLower_wasserstein_one_tendsto
      hdepth hmpos A x
    have hqW1 := hW1.eventually_const_lt hq
    filter_upwards [hqW1] with d hd
    exact hd.trans_le (normalizedWasserstein_one_le_two _ _)
  · intro q hq
    filter_upwards [] with d
    by_cases hd : 1 ≤ d
    · rw [manuscriptDeterminantCorrectedProcessLawAllDimensions_eq
        d (m d) hd,
        specialOrthogonalHaarAmbientAllDimensions_eq d hd]
      exact (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
        d hd _).trans_lt hq
    · simp only [manuscriptDeterminantCorrectedProcessLawAllDimensions,
        specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
      exact (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
        (by omega) _).trans_lt hq

theorem manuscriptDeterminantCorrected_sublinearDepth_obstruction
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m)
    (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedProcessLawAllDimensions
          d (m d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) ∧
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedProcessLawAllDimensions
          d (m d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) :=
  ⟨manuscriptDeterminantCorrected_strongLower_wasserstein_one_tendsto
      hdepth hmpos A x,
    manuscriptDeterminantCorrected_strongLower_wasserstein_two_tendsto
      hdepth hmpos A x⟩

/-! ## Total-variation singularity -/

def manuscriptDeterminantCorrectionSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  samplerRange d m A x ∪
    (fun U ↦ manuscriptParityReflection d true * U) ''
      samplerRange d m A x

theorem isCompact_manuscriptDeterminantCorrectionSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact (manuscriptDeterminantCorrectionSupportEnvelope d m hd A x) := by
  apply (isCompact_samplerRange d m A x).union
  exact (isCompact_samplerRange d m A x).image
    (continuous_const.mul continuous_id)

theorem measurableSet_manuscriptDeterminantCorrectionSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet
      (manuscriptDeterminantCorrectionSupportEnvelope d m hd A x) :=
  (isCompact_manuscriptDeterminantCorrectionSupportEnvelope
    d m hd A x).isClosed.measurableSet

theorem manuscriptDeterminantCorrection_mem_supportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x U : OrthogonalMatrix (d + 1))
    (hU : U ∈ samplerRange d m A x) :
    manuscriptDeterminantCorrection d hd U ∈
      manuscriptDeterminantCorrectionSupportEnvelope d m hd A x := by
  cases hparity : orthogonalMatrixParity U with
  | false =>
      left
      simpa [manuscriptDeterminantCorrection, hparity] using hU
  | true =>
      right
      refine ⟨U, hU, ?_⟩
      simp [manuscriptDeterminantCorrection, hparity]

theorem manuscriptDeterminantCorrectedProcessLaw_supportEnvelope_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedProcessLaw d m hd A x :
      Measure (OrthogonalMatrix (d + 1)))
        (manuscriptDeterminantCorrectionSupportEnvelope d m hd A x) = 1 := by
  rw [manuscriptDeterminantCorrectedProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_manuscriptDeterminantCorrection d hd)
      (measurableSet_manuscriptDeterminantCorrectionSupportEnvelope
        d m hd A x)]
  apply le_antisymm
  · exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · rw [← processLaw_samplerRange_eq_one d m A x]
    apply measure_mono
    intro U hU
    exact manuscriptDeterminantCorrection_mem_supportEnvelope
      d m hd A x U hU

theorem orthogonalHaar_manuscriptSupportEnvelope_eq_zero_of_samplerRange
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hnull : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) (samplerRange d m A x) = 0) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1)))
        (manuscriptDeterminantCorrectionSupportEnvelope d m hd A x) = 0 := by
  unfold manuscriptDeterminantCorrectionSupportEnvelope
  rw [measure_union_null hnull]
  exact orthogonalHaar_image_mul_left_eq_zero
    (manuscriptParityReflection d true) (samplerRange d m A x) hnull

theorem manuscriptDeterminantCorrectedProcessLaw_totalVariation_eq_one_of_dimension
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    totalVariationDistance
        (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) = 1 := by
  let E := manuscriptDeterminantCorrectionSupportEnvelope d m hd A x
  have hfull : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) E = 0 := by
    apply orthogonalHaar_manuscriptSupportEnvelope_eq_zero_of_samplerRange
      d m hd A x
    exact haarProbability_samplerRange_eq_zero_of_ac_hausdorff d m A x
      (haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure_unconditional
        d (by omega)) hdim
  have htarget : (specialOrthogonalHaarAmbient d hd :
      Measure (OrthogonalMatrix (d + 1))) E = 0 :=
    (specialOrthogonalHaarAmbient_absolutelyContinuous d hd) hfull
  exact totalVariationDistance_eq_one_of_full_null _ _
    (measurableSet_manuscriptDeterminantCorrectionSupportEnvelope
      d m hd A x)
    (manuscriptDeterminantCorrectedProcessLaw_supportEnvelope_eq_one
      d m hd A x) htarget

theorem manuscriptDeterminantCorrectedProcessLaw_totalVariation_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hm : 2 * m < d + 1) :
    totalVariationDistance
        (manuscriptDeterminantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) = 1 := by
  apply manuscriptDeterminantCorrectedProcessLaw_totalVariation_eq_one_of_dimension
  rw [orthogonalGroupDimension_succ]
  have heven : 2 ∣ (d + 1) * d := by
    simpa [mul_comm] using (even_iff_two_dvd.mp (Nat.even_mul_succ_self d))
  have hcastdim : (↑((d + 1) * d / 2) : ℝ) =
      (d + 1 : ℝ) * d / 2 := by
    rw [Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul]
    norm_num [Nat.cast_add]
  have hmR : (2 : ℝ) * m < d + 1 := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hreal : (↑(m * d) : ℝ) < (↑((d + 1) * d / 2) : ℝ) := by
    rw [hcastdim, Nat.cast_mul]
    nlinarith
  exact_mod_cast hreal

/-! ## Varying ordered-tree upper bound and the exact two-dimensional endpoint -/

theorem manuscriptDeterminantCorrectedOrderedTreeProcessLaw_one_eq_specialOrthogonalHaar
    (m : ℕ) (hm : 1 ≤ m) (T : Fin m → OrderedRootedTree 1)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) :
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw
        1 m (by omega) T A x =
      specialOrthogonalHaarAmbient 1 (by omega) := by
  unfold manuscriptDeterminantCorrectedOrderedTreeProcessLaw
  simpa only [orderedTreeProcessLaw_one_eq_haarProbability m hm T A x] using
    (orthogonalHaar_map_manuscriptDeterminantCorrection 1 (by omega))

theorem orderedTreeProcessComponentPair_manuscriptCorrectedRealizedLeft_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).realizedLeft
        (manuscriptDeterminantCorrectedRealization d hd)
        (measurable_manuscriptDeterminantCorrectedRealization d hd) =
      manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x := by
  rw [← MatchedComponentPair.realizedLeft_map_manuscriptDeterminantCorrection
    d hd (orderedTreeProcessComponentPair d m hd T A x)]
  rw [orderedTreeProcessComponentPair_realizedLeft_eq]
  rfl

theorem orderedTreeProcessComponentPair_manuscriptCorrectedRealizedRight_eq
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).realizedRight
        (manuscriptDeterminantCorrectedRealization d hd)
        (measurable_manuscriptDeterminantCorrectedRealization d hd) =
      specialOrthogonalHaarAmbient d hd := by
  rw [← MatchedComponentPair.realizedRight_map_manuscriptDeterminantCorrection
    d hd (orderedTreeProcessComponentPair d m hd T A x)]
  rw [orderedTreeProcessComponentPair_realizedRight_eq_haar
    d m hd hm T A x]
  exact orthogonalHaar_map_manuscriptDeterminantCorrection d hd

theorem manuscriptDeterminantCorrectedOrderedTree_normalized_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  rw [← orderedTreeProcessComponentPair_manuscriptCorrectedRealizedLeft_eq
      d m (by omega) T A x,
    ← orderedTreeProcessComponentPair_manuscriptCorrectedRealizedRight_eq
      d m (by omega) hm T A x]
  calc
    normalizedWasserstein 2 (d + 1)
        ((orderedTreeProcessComponentPair d m (by omega) T A x).realizedLeft
          (manuscriptDeterminantCorrectedRealization d (by omega))
          (measurable_manuscriptDeterminantCorrectedRealization
            d (by omega)))
        ((orderedTreeProcessComponentPair d m (by omega) T A x).realizedRight
          (manuscriptDeterminantCorrectedRealization d (by omega))
          (measurable_manuscriptDeterminantCorrectedRealization
            d (by omega))) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (orderedTreeProcessComponentPair d m (by omega) T A x).wasserstein :=
      normalizedWasserstein_manuscriptDeterminantCorrectedRealization_le
        d (by omega) _
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (orderedTreeProcessComponentPair_wasserstein_le
          d m (by omega) T A x (fun S ↦
            correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
              d hd S)) bot_le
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
      rw [← ENNReal.ofReal_mul (normalizedComparisonFactor_nonneg (d + 1)),
        comparison_mul_intrinsicDiameterBound,
        ENNReal.ofReal_mul (diameterConstant_nonneg (d + 1))]

theorem manuscriptDeterminantCorrectedOrderedTree_normalized_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
  (manuscriptDeterminantCorrectedOrderedTree_normalized_rate_bound_unconditional
    d m hd hm T A x).trans (ENNReal.ofReal_le_ofReal
      (diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)))

theorem manuscriptDeterminantCorrectedOrderedTree_normalized_upper_min_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) _
  · exact manuscriptDeterminantCorrectedOrderedTree_normalized_rate_bound_unconditional
      d m hd hm T A x

theorem manuscriptDeterminantCorrectedOrderedTree_normalized_upper_min_exp_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) _
  · exact manuscriptDeterminantCorrectedOrderedTree_normalized_exponential_bound_unconditional
      d m hd hm T A x

theorem manuscriptDeterminantCorrectedOrderedTree_frobenius_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
            d m (by omega) T A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (manuscriptDeterminantCorrectedOrderedTree_normalized_rate_bound_unconditional
          d m hd hm T A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc, sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

theorem manuscriptDeterminantCorrectedOrderedTree_frobenius_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
            d m (by omega) T A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (manuscriptDeterminantCorrectedOrderedTree_normalized_exponential_bound_unconditional
          d m hd hm T A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

theorem manuscriptDeterminantCorrectedOrderedTree_wasserstein_upper_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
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
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨
    manuscriptDeterminantCorrectedOrderedTree_normalized_upper_min_unconditional
      d m hd hm T A x, ?_,
    manuscriptDeterminantCorrectedOrderedTree_frobenius_rate_bound_unconditional
      d m hd hm T A x,
    manuscriptDeterminantCorrectedOrderedTree_frobenius_exponential_bound_unconditional
      d m hd hm T A x⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

/-! ## Literal corrected ordered-tree support and cover -/

def manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  if hd : 1 ≤ d then
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x
  else orderedTreeProcessLaw d m T A x

theorem manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions_eq
    (d m : ℕ) (hd : 1 ≤ d) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
        d m T A x =
      manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x := by
  simp [manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions, hd]

theorem manuscriptDeterminantCorrectedOrderedTreeProcessLaw_det_eq_one
    (d m : ℕ) (hd : 1 ≤ d) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x :
      Measure (OrthogonalMatrix (d + 1))) {U | U.1.det = 1} = 1 := by
  rw [manuscriptDeterminantCorrectedOrderedTreeProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_manuscriptDeterminantCorrection d hd)]
  · rw [show manuscriptDeterminantCorrection d hd ⁻¹' {U | U.1.det = 1} =
        Set.univ by
      ext U
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact manuscriptDeterminantCorrection_det d hd U]
    exact measure_univ
  · exact isClosed_eq continuous_subtype_val.matrix_det
      continuous_const |>.measurableSet

def manuscriptDeterminantCorrectedOrderedTreeProcessSupport
    (d m : ℕ) (hd : 1 ≤ d) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  manuscriptDeterminantCorrection d hd ''
    orderedTreeProcessSupport d m T A x

theorem isCompact_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
    (d m : ℕ) (hd : 1 ≤ d) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact
      (manuscriptDeterminantCorrectedOrderedTreeProcessSupport
        d m hd T A x) :=
  (isCompact_orderedTreeProcessSupport d m T A x).image
    (continuous_manuscriptDeterminantCorrection d hd)

theorem measurableSet_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
    (d m : ℕ) (hd : 1 ≤ d) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet
      (manuscriptDeterminantCorrectedOrderedTreeProcessSupport
        d m hd T A x) :=
  (isCompact_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
    d m hd T A x).isClosed.measurableSet

theorem manuscriptDeterminantCorrectedOrderedTreeProcessLaw_support_eq_one
    (d m : ℕ) (hd : 1 ≤ d) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x :
      Measure (OrthogonalMatrix (d + 1)))
        (manuscriptDeterminantCorrectedOrderedTreeProcessSupport
          d m hd T A x) = 1 := by
  rw [manuscriptDeterminantCorrectedOrderedTreeProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_manuscriptDeterminantCorrection d hd)
      (measurableSet_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
        d m hd T A x)]
  apply le_antisymm prob_le_one
  rw [← orderedTreeProcessLaw_support_eq_one d m T A x]
  apply measure_mono
  intro U hU
  exact ⟨U, hU, rfl⟩

def manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Finset (OrthogonalMatrix (d + 1)) := by
  classical
  exact Finset.univ.image (fun g : ProcessGridIndex d m q ↦
    manuscriptDeterminantCorrection d hd
      (orderedTreeProcessGridCenter d m q T A x g))

theorem card_manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters_le
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters
      d m q hd T A x).card ≤
      Nat.factorial (d + 1) ^ m * q ^ (m * d) := by
  classical
  calc
    (manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters
        d m q hd T A x).card ≤
        (Finset.univ : Finset (ProcessGridIndex d m q)).card :=
      Finset.card_image_le
    _ = Fintype.card (ProcessGridIndex d m q) := Finset.card_univ
    _ = Nat.factorial (d + 1) ^ m * q ^ (m * d) :=
      card_processGridIndex d m q

theorem manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters_isNet
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d) (hq : 0 < q)
    (T : Fin m → OrderedRootedTree d) {C : ℝ}
    (hLip : ∀ t, OrderedTreeSweepSupLipschitz d (T t) C)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∀ y ∈ manuscriptDeterminantCorrectedOrderedTreeProcessSupport
        d m hd T A x,
      ∃ z ∈ manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters
          d m q hd T A x,
        z ∈ manuscriptDeterminantCorrectedOrderedTreeProcessSupport
          d m hd T A x ∧
        normalizedDistance y z ≤ (m : ℝ) * (C * (Real.pi / q)) := by
  classical
  rintro y ⟨y₀, ⟨omega, rfl⟩, rfl⟩
  obtain ⟨g, hcoord, hperm⟩ :=
    exists_processGridRandomness_approx d m q hq omega
  let omega' : ProcessRandomness d m := processGridRandomness d m q g
  let z₀ : OrthogonalMatrix (d + 1) :=
    orderedTreeProcessGridCenter d m q T A x g
  refine ⟨manuscriptDeterminantCorrection d hd z₀, ?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩
  · refine ⟨z₀, ?_, rfl⟩
    exact orderedTreeProcessGridCenter_mem_support d m q T A x g
  · rw [normalizedDistance_manuscriptDeterminantCorrection_eq_of_parity_eq
      d hd]
    · exact normalizedDistance_orderedTreeProcessOutput_le_of_sup
        d m T hLip A x omega omega' hcoord (fun t ↦ (hperm t).symm)
    · exact orthogonalMatrixParity_orderedTreeProcessOutput_eq_of_permutations_eq
        d m T A x omega omega' (fun t ↦ (hperm t).symm)

theorem exists_manuscriptDeterminantCorrectedOrderedTreeProcessSupport_cover
    {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m *
        coverGridSize m delta ^ (m * d) ∧
      (∀ z ∈ Z, z ∈
        manuscriptDeterminantCorrectedOrderedTreeProcessSupport
          d m hd T A x) ∧
      ∀ y ∈ manuscriptDeterminantCorrectedOrderedTreeProcessSupport
          d m hd T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  classical
  let q := coverGridSize m delta
  have hq : 0 < q := coverGridSize_pos hm hdelta
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let Z := manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters
    d m q hd T A x
  refine ⟨Z,
    card_manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters_le
      d m q hd T A x, ?_, ?_⟩
  · intro z hz
    dsimp only [Z,
      manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters] at hz
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨orderedTreeProcessGridCenter d m q T A x g,
      orderedTreeProcessGridCenter_mem_support d m q T A x g, rfl⟩
  · intro y hy
    obtain ⟨z, hz, _, hdist⟩ :=
      manuscriptDeterminantCorrectedOrderedTreeProcessGridCenters_isNet
        d m q hd hq T
        (fun t ↦ orderedTreeSweepSupLipschitz_sharp d (T t) (by omega))
        A x y hy
    refine ⟨z, hz, ?_⟩
    exact hdist.trans (by
      simpa [q, mul_assoc] using coverGridSize_radius_le hm hdelta)

theorem exists_manuscriptDeterminantCorrectedOrderedTreeProcessSupport_cover_one_div_four
    {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m * (40 * m) ^ (m * d) ∧
      (∀ z ∈ Z, z ∈
        manuscriptDeterminantCorrectedOrderedTreeProcessSupport
          d m hd T A x) ∧
      ∀ y ∈ manuscriptDeterminantCorrectedOrderedTreeProcessSupport
          d m hd T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ (1 / 4 : ℝ) := by
  obtain ⟨Z, hcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedOrderedTreeProcessSupport_cover
      hd hm (by norm_num : (0 : ℝ) < 1 / 4) T A x
  refine ⟨Z, ?_, hZS, hnet⟩
  exact hcard.trans (Nat.mul_le_mul_left _ <|
    Nat.pow_le_pow_left (coverGridSize_one_div_four_le m) _)

/-- Exact real-`p` lower bound for the literal diagonal-corrected,
time-varying ordered-tree sampler. -/
theorem manuscriptDeterminantCorrectedOrderedTree_explicitLowerBound_realExponent_succ
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      normalizedWassersteinReal p (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedOrderedTreeProcessSupport_cover_one_div_four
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
      exact manuscriptDeterminantCorrection_det d (by omega) U
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet (by norm_num) hRlt (by norm_num) (by norm_num)
  have hsep := normalizedFiniteNetSeparationReal (n := d + 1) (by omega)
    (source := manuscriptDeterminantCorrectedOrderedTreeProcessLaw
      d m (by omega) T A x)
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
      d m (by omega) T A x)
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw_support_eq_one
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
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw
          d m (by omega) T A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
      norm_num at hsep ⊢
      exact hsep

/-! ## Literal corrected ordered-tree strong lower limits -/

/-- Pointwise strong-lower witness for the literal diagonal-corrected,
time-varying ordered-tree sampler. -/
theorem manuscriptDeterminantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_pointwise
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
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_manuscriptDeterminantCorrectedOrderedTreeProcessSupport_cover
      hd hm (strongLowerDelta_pos hr) T A x
  apply specialOrthogonal_strongLowerWitness_le_wasserstein_one_of_cover
    d m hd
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x)
    (manuscriptDeterminantCorrectedOrderedTreeProcessSupport d m hd T A x)
    (measurableSet_manuscriptDeterminantCorrectedOrderedTreeProcessSupport
      d m hd T A x)
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw_support_eq_one
      d m hd T A x)
    Z hr0 hr
  · simpa [strongLowerCoverCard] using hZcard
  · exact hZS
  · intro z hz
    obtain ⟨U, _hU, rfl⟩ := hz
    exact manuscriptDeterminantCorrection_det d hd U
  · exact hnet

/-- The pointwise ordered-tree strong-lower witness, uniformly eventually
in the ambient dimension. -/
theorem manuscriptDeterminantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_eventually
    {m : ℕ → ℕ} (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ∀ᶠ d : ℕ in atTop,
      strongLowerWitness m r d ≤
        normalizedWasserstein 1 (d + 1)
          (manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
            d (m d) (T d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d) := by
  have hdpos : ∀ᶠ d : ℕ in atTop, 1 ≤ d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ hd⟩
  filter_upwards [hdpos] with d hd
  rw [manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions_eq
      d (m d) hd,
    specialOrthogonalHaarAmbientAllDimensions_eq d hd]
  simpa [strongLowerWitness, strongLowerError] using
    (manuscriptDeterminantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_pointwise
      d (m d) hd (hmpos d) (T d) (A d) (x d) hr0 hr)

/-- At every sublinear logarithmic depth, the literal diagonal-corrected
ordered-tree sampler remains asymptotically maximally far from Haar in `W₁`. -/
theorem manuscriptDeterminantCorrectedOrderedTree_strongLower_wasserstein_one_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m)
    (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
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
    have hr : r < Real.sqrt 2 := by dsimp [r]; linarith
    have hqr : q < ENNReal.ofReal r := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hqtop]
      dsimp [r]
      linarith
    have hwitness := tendsto_strongLowerWitness hdepth hr0 hr
    have hqlower := hwitness.eventually_const_lt hqr
    have hsep :=
      manuscriptDeterminantCorrectedOrderedTree_strongLowerWitness_le_wasserstein_one_eventually
        hmpos T A x hr0 hr
    filter_upwards [hqlower, hsep] with d hd hle
    exact hd.trans_le hle
  · intro q hq
    filter_upwards [] with d
    by_cases hd : 1 ≤ d
    · rw [manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions_eq
        d (m d) hd,
        specialOrthogonalHaarAmbientAllDimensions_eq d hd]
      exact ((normalizedWasserstein_one_le_two _ _).trans
        (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
          d hd _)).trans_lt hq
    · simp only [
        manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions,
        specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
      exact ((normalizedWasserstein_one_le_two _ _).trans
        (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
          (by omega) _)).trans_lt hq

/-- At every sublinear logarithmic depth, the literal diagonal-corrected
ordered-tree sampler remains asymptotically maximally far from Haar in `W₂`. -/
theorem manuscriptDeterminantCorrectedOrderedTree_strongLower_wasserstein_two_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m)
    (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
          d (m d) (T d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hW1 :=
      manuscriptDeterminantCorrectedOrderedTree_strongLower_wasserstein_one_tendsto
        hdepth hmpos T A x
    have hqW1 := hW1.eventually_const_lt hq
    filter_upwards [hqW1] with d hd
    exact hd.trans_le (normalizedWasserstein_one_le_two _ _)
  · intro q hq
    filter_upwards [] with d
    by_cases hd : 1 ≤ d
    · rw [manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions_eq
        d (m d) hd,
        specialOrthogonalHaarAmbientAllDimensions_eq d hd]
      exact (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
        d hd _).trans_lt hq
    · simp only [
        manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions,
        specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
      exact (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
        (by omega) _).trans_lt hq

/-- The literal diagonal-corrected ordered-tree strong lower limits,
packaged together. -/
theorem manuscriptDeterminantCorrectedOrderedTree_sublinearDepth_obstruction
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m)
    (hmpos : ∀ d, 0 < m d)
    (T : (d : ℕ) → Fin (m d) → OrderedRootedTree d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
          d (m d) (T d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) ∧
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (manuscriptDeterminantCorrectedOrderedTreeProcessLawAllDimensions
          d (m d) (T d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) :=
  ⟨manuscriptDeterminantCorrectedOrderedTree_strongLower_wasserstein_one_tendsto
      hdepth hmpos T A x,
    manuscriptDeterminantCorrectedOrderedTree_strongLower_wasserstein_two_tendsto
      hdepth hmpos T A x⟩

/-! ## Literal corrected ordered-tree total-variation singularity -/

/-- A compact envelope containing the literal diagonal-corrected
ordered-tree range. -/
def manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  orderedTreeProcessSupport d m T A x ∪
    (fun U ↦ manuscriptParityReflection d true * U) ''
      orderedTreeProcessSupport d m T A x

theorem isCompact_manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact
      (manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
        d m hd T A x) := by
  apply (isCompact_orderedTreeProcessSupport d m T A x).union
  exact (isCompact_orderedTreeProcessSupport d m T A x).image
    (continuous_const.mul continuous_id)

theorem measurableSet_manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet
      (manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
        d m hd T A x) :=
  (isCompact_manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
    d m hd T A x).isClosed.measurableSet

theorem manuscriptDeterminantCorrection_mem_orderedTreeSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x U : OrthogonalMatrix (d + 1))
    (hU : U ∈ orderedTreeProcessSupport d m T A x) :
    manuscriptDeterminantCorrection d hd U ∈
      manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
        d m hd T A x := by
  cases hparity : orthogonalMatrixParity U with
  | false =>
      left
      simpa [manuscriptDeterminantCorrection, hparity] using hU
  | true =>
      right
      exact ⟨U, hU, by simp [manuscriptDeterminantCorrection, hparity]⟩

theorem manuscriptDeterminantCorrectedOrderedTreeProcessLaw_supportEnvelope_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x :
      Measure (OrthogonalMatrix (d + 1)))
        (manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
          d m hd T A x) = 1 := by
  rw [manuscriptDeterminantCorrectedOrderedTreeProcessLaw,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_manuscriptDeterminantCorrection d hd)
      (measurableSet_manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
        d m hd T A x)]
  apply le_antisymm prob_le_one
  rw [← orderedTreeProcessLaw_support_eq_one d m T A x]
  apply measure_mono
  intro U hU
  exact manuscriptDeterminantCorrection_mem_orderedTreeSupportEnvelope
    d m hd T A x U hU

theorem orthogonalHaar_manuscriptOrderedTreeSupportEnvelope_eq_zero
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1)))
        (manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
          d m hd T A x) = 0 := by
  have hnull := haarProbability_orderedTreeProcessSupport_eq_zero
    d m (by omega) T A x hdim
  unfold manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
  rw [measure_union_null hnull]
  exact orthogonalHaar_image_mul_left_eq_zero
    (manuscriptParityReflection d true)
    (orderedTreeProcessSupport d m T A x) hnull

/-- Dimension-form total-variation singularity for the literal
diagonal-corrected ordered-tree law. -/
theorem manuscriptDeterminantCorrectedOrderedTreeProcessLaw_totalVariation_eq_one_of_dimension
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    totalVariationDistance
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) = 1 := by
  let E := manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
    d m hd T A x
  have hfull : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) E = 0 :=
    orthogonalHaar_manuscriptOrderedTreeSupportEnvelope_eq_zero
      d m hd T A x hdim
  have htarget : (specialOrthogonalHaarAmbient d hd :
      Measure (OrthogonalMatrix (d + 1))) E = 0 :=
    (specialOrthogonalHaarAmbient_absolutelyContinuous d hd) hfull
  exact totalVariationDistance_eq_one_of_full_null _ _
    (measurableSet_manuscriptDeterminantCorrectionOrderedTreeSupportEnvelope
      d m hd T A x)
    (manuscriptDeterminantCorrectedOrderedTreeProcessLaw_supportEnvelope_eq_one
      d m hd T A x)
    htarget

/-- If `2m < d+1`, the literal diagonal-corrected ordered-tree law and
`SO(d+1)` Haar are mutually singular in total variation. -/
theorem manuscriptDeterminantCorrectedOrderedTreeProcessLaw_totalVariation_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hm : 2 * m < d + 1) :
    totalVariationDistance
        (manuscriptDeterminantCorrectedOrderedTreeProcessLaw d m hd T A x)
        (specialOrthogonalHaarAmbient d hd) = 1 := by
  apply
    manuscriptDeterminantCorrectedOrderedTreeProcessLaw_totalVariation_eq_one_of_dimension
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

end

end RotationMixing

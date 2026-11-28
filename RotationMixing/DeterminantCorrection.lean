import RotationMixing.MainUpperUnconditional
import RotationMixing.MainLower
import RotationMixing.StrongLower
import RotationMixing.RealExponentWasserstein
import RotationMixing.DimensionTwo

/-!
# An auxiliary component correction and the sampler on `SO(n)`

This file develops an algebraically convenient version of determinant
correction using the transposition reflection that already labels the two
determinant components in the coupling construction.  The correction is made
on the **left**:

`C(U) = J_(det U) U`,

where `J` is that transposition reflection.  It is an isometry on each fixed
component, but no global nonexpansion claim across the two components is made.

The manuscript's literal choice `J_- = diag(-1,1,...,1)`, together with the
transfer of every stated result to that exact map, is exposed in
`DiagonalDeterminantCorrection`.
-/

open Matrix MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix.Norms.Frobenius Topology

namespace RotationMixing

noncomputable section

/-- The auxiliary transposition-based componentwise determinant correction,
as an ambient orthogonal matrix.  Its value always has determinant one. -/
def determinantCorrection (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) : OrthogonalMatrix (d + 1) :=
  componentParityReflection d hd (orthogonalMatrixParity U) * U

@[simp]
theorem determinantCorrection_val (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) :
    (determinantCorrection d hd U).1 =
      (componentParityReflection d hd (orthogonalMatrixParity U)).1 * U.1 :=
  rfl

/-- Pointwise, determinant correction lands in the determinant-one component. -/
@[simp]
theorem determinantCorrection_det (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) :
    Matrix.det (determinantCorrection d hd U).1 = 1 := by
  rw [determinantCorrection_val, Matrix.det_mul,
    componentParityReflection_det,
    componentParitySign_orthogonalMatrixParity]
  exact orthogonalMatrix_det_mul_self U

/-- The same correction bundled as a point of the determinant-one component. -/
def determinantCorrectionComponent (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) : OrthogonalDetComponent (d + 1) 1 :=
  ⟨determinantCorrection d hd U, determinantCorrection_det d hd U⟩

@[simp]
theorem determinantCorrectionComponent_val (d : ℕ) (hd : 1 ≤ d)
    (U : OrthogonalMatrix (d + 1)) :
    (determinantCorrectionComponent d hd U).1 = determinantCorrection d hd U :=
  rfl

/-- Determinant parity is a measurable two-valued function. -/
theorem measurable_orthogonalMatrixParity (n : ℕ) :
    Measurable (orthogonalMatrixParity : OrthogonalMatrix n → Bool) := by
  unfold orthogonalMatrixParity
  apply Measurable.ite
  · exact measurableSet_singleton (-1 : ℝ) |>.preimage
      continuous_subtype_val.matrix_det.measurable
  · exact measurable_const
  · exact measurable_const

/-- The determinant correction is Borel measurable (it is continuous on
each of the two clopen determinant components). -/
theorem measurable_determinantCorrection (d : ℕ) (hd : 1 ≤ d) :
    Measurable (determinantCorrection d hd) := by
  unfold determinantCorrection
  have hreflection : Measurable (componentParityReflection d hd) :=
    Measurable.of_discrete
  exact (hreflection.comp
    (measurable_orthogonalMatrixParity (d + 1))).mul measurable_id

theorem measurable_determinantCorrectionComponent (d : ℕ) (hd : 1 ≤ d) :
    Measurable (determinantCorrectionComponent d hd) := by
  apply (orthogonalDetComponent_val_isClosedEmbedding
    (d + 1) 1).measurableEmbedding.measurable_comp_iff.1
  exact measurable_determinantCorrection d hd

/-- A determinant component is clopen inside the orthogonal group. -/
theorem isClopen_orthogonalMatrix_det_eq_neg_one (n : ℕ) :
    IsClopen {U : OrthogonalMatrix n | U.1.det = -1} := by
  constructor
  · exact isClosed_eq continuous_subtype_val.matrix_det continuous_const
  · rw [← isClosed_compl_iff]
    have hclosed : IsClosed {U : OrthogonalMatrix n | U.1.det = 1} :=
      isClosed_eq continuous_subtype_val.matrix_det continuous_const
    convert hclosed using 1
    ext U
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rcases orthogonalMatrix_det_eq_one_or_neg_one U with hU | hU
    · norm_num [hU]
    · norm_num [hU]

/-- Although it is defined by a parity test, determinant correction is
continuous on the orthogonal group because its two components are clopen. -/
theorem continuous_determinantCorrection (d : ℕ) (hd : 1 ≤ d) :
    Continuous (determinantCorrection d hd) := by
  rw [show determinantCorrection d hd =
      fun U : OrthogonalMatrix (d + 1) ↦
        if U.1.det = -1 then componentParityReflection d hd true * U
        else componentParityReflection d hd false * U by
    funext U
    unfold determinantCorrection orthogonalMatrixParity
    split_ifs <;> rfl]
  let s : Set (OrthogonalMatrix (d + 1)) := {U | U.1.det = -1}
  have hs : IsClopen s := isClopen_orthogonalMatrix_det_eq_neg_one (d + 1)
  refine continuous_if (fun U hU ↦ ?_)
    (continuous_const.mul continuous_id).continuousOn
    (continuous_const.mul continuous_id).continuousOn
  rw [show frontier s = ∅ from hs.frontier_eq] at hU
  exact hU.elim

/-- Conditional Haar on `SO(d+1)`, represented in the ambient orthogonal
group so that its metric is exactly the Frobenius metric of the manuscript. -/
def specialOrthogonalHaarAmbient (d : ℕ) (hd : 1 ≤ d) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  decodedComponentHaar d hd false

/-- The determinant-corrected sampler law. -/
def determinantCorrectedProcessLaw (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (processLaw d m A x).map (measurable_determinantCorrection d hd).aemeasurable

/-- Total-dimension wrapper used in asymptotic statements.  The exceptional
one-by-one matrix at index `d=0` is assigned the original law; this single
value is irrelevant to every `atTop` limit. -/
def determinantCorrectedProcessLawAllDimensions (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  if hd : 1 ≤ d then determinantCorrectedProcessLaw d m hd A x
  else processLaw d m A x

/-- Total-dimension wrapper for the conditional target, with ordinary Haar
at the irrelevant exceptional index `d=0`. -/
def specialOrthogonalHaarAmbientAllDimensions (d : ℕ) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  if hd : 1 ≤ d then specialOrthogonalHaarAmbient d hd
  else haarProbability (OrthogonalMatrix (d + 1))

theorem determinantCorrectedProcessLawAllDimensions_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    determinantCorrectedProcessLawAllDimensions d m A x =
      determinantCorrectedProcessLaw d m hd A x := by
  simp only [determinantCorrectedProcessLawAllDimensions, dif_pos hd]

theorem specialOrthogonalHaarAmbientAllDimensions_eq
    (d : ℕ) (hd : 1 ≤ d) :
    specialOrthogonalHaarAmbientAllDimensions d =
      specialOrthogonalHaarAmbient d hd := by
  simp only [specialOrthogonalHaarAmbientAllDimensions, dif_pos hd]

/-! ## Componentwise isometry and label-aware realization -/

theorem orthogonalMatrixParity_componentParityDecodeRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    orthogonalMatrixParity
        (componentParityDecodeRealization d hd sigma U) = sigma := by
  cases sigma <;>
    simp [orthogonalMatrixParity, componentParityDecodeRealization,
      Matrix.det_mul, U.2, componentParitySign] <;> norm_num

/-- Correcting a decoded component point multiplies it on the left by the
same fixed reflection carried by its label. -/
theorem determinantCorrection_componentParityDecodeRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    determinantCorrection d hd
        (componentParityDecodeRealization d hd sigma U) =
      componentParityReflection d hd sigma *
        componentParityDecodeRealization d hd sigma U := by
  rw [determinantCorrection]
  rw [orthogonalMatrixParity_componentParityDecodeRealization]

/-- The corrected, label-aware realization of the common determinant-one
component into ambient `SO(d+1)`. -/
def determinantCorrectedRealization (d : ℕ) (hd : 1 ≤ d)
    (sigma : Bool) (U : OrthogonalDetComponent (d + 1) 1) :
    OrthogonalMatrix (d + 1) :=
  determinantCorrection d hd
    (componentParityDecodeRealization d hd sigma U)

theorem measurable_determinantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    Measurable (determinantCorrectedRealization d hd sigma) :=
  (measurable_determinantCorrection d hd).comp
    (measurable_componentParityDecodeRealization d hd sigma)

@[simp]
theorem determinantCorrectedRealization_det
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    Matrix.det (determinantCorrectedRealization d hd sigma U).1 = 1 :=
  determinantCorrection_det d hd _

/-- On every fixed determinant component, correction preserves Frobenius
distance exactly. -/
theorem frobeniusDistance_determinantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    frobeniusDistance (determinantCorrectedRealization d hd sigma U)
        (determinantCorrectedRealization d hd sigma V) =
      frobeniusDistance U.1 V.1 := by
  rw [determinantCorrectedRealization, determinantCorrectedRealization,
    determinantCorrection_componentParityDecodeRealization,
    determinantCorrection_componentParityDecodeRealization,
    frobeniusDistance_mul_left]
  exact frobeniusDistance_mul_right U.1 V.1
    (componentParityReflection d hd sigma)

/-- The corresponding exact isometry statement in normalized Frobenius
units. -/
theorem normalizedDistance_determinantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    normalizedDistance (determinantCorrectedRealization d hd sigma U)
        (determinantCorrectedRealization d hd sigma V) =
      normalizedDistance U.1 V.1 := by
  simp only [normalizedDistance,
    frobeniusDistance_determinantCorrectedRealization]

/-- Correction also preserves the ambient extended metric on each fixed
determinant component. -/
theorem edist_determinantCorrection_eq_of_parity_eq
    (d : ℕ) (hd : 1 ≤ d) (U V : OrthogonalMatrix (d + 1))
    (hparity : orthogonalMatrixParity U = orthogonalMatrixParity V) :
    edist (determinantCorrection d hd U)
        (determinantCorrection d hd V) = edist U V := by
  rw [edist_dist, edist_dist]
  change ENNReal.ofReal
      (frobeniusDistance (determinantCorrection d hd U)
        (determinantCorrection d hd V)) =
    ENNReal.ofReal (frobeniusDistance U V)
  unfold determinantCorrection
  rw [hparity, frobeniusDistance_mul_left]

/-- The normalized Frobenius form of fixed-component isometry. -/
theorem normalizedDistance_determinantCorrection_eq_of_parity_eq
    (d : ℕ) (hd : 1 ≤ d) (U V : OrthogonalMatrix (d + 1))
    (hparity : orthogonalMatrixParity U = orthogonalMatrixParity V) :
    normalizedDistance (determinantCorrection d hd U)
        (determinantCorrection d hd V) = normalizedDistance U V := by
  unfold normalizedDistance determinantCorrection
  rw [hparity, frobeniusDistance_mul_left]

/-- Sampler outputs driven by the same permutation sequence have the same
determinant, regardless of their angle coordinates. -/
theorem processOutput_det_eq_of_permutations_eq
    (d m : ℕ) (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m)
    (hperm : ∀ t, (omega t).2 = (omega' t).2) :
    (processOutput d m A x omega).1.det =
      (processOutput d m A x omega').1.det := by
  unfold processOutput
  have aux (l : List (Fin m))
      (X Y : OrthogonalMatrix (d + 1)) (hXY : X.1.det = Y.1.det) :
      (l.foldl (fun Z t ↦ A t.succ * sweepFactor d (omega t) * Z) X).1.det =
        (l.foldl (fun Z t ↦ A t.succ * sweepFactor d (omega' t) * Z) Y).1.det := by
    induction l generalizing X Y with
    | nil => exact hXY
    | cons t l ih =>
        simp only [List.foldl_cons]
        apply ih
        change Matrix.det
            ((A t.succ).1 * (sweepFactor d (omega t)).1 * X.1) =
          Matrix.det
            ((A t.succ).1 * (sweepFactor d (omega' t)).1 * Y.1)
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
          sweepFactor_det, sweepFactor_det]
        rw [hperm t, hXY]
  exact aux (List.finRange m) (A 0 * x) (A 0 * x) rfl

theorem orthogonalMatrixParity_processOutput_eq_of_permutations_eq
    (d m : ℕ) (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m)
    (hperm : ∀ t, (omega t).2 = (omega' t).2) :
    orthogonalMatrixParity (processOutput d m A x omega) =
      orthogonalMatrixParity (processOutput d m A x omega') := by
  unfold orthogonalMatrixParity
  rw [processOutput_det_eq_of_permutations_eq d m A x omega omega' hperm]

/-! ## Corrected sampler support and its unchanged branchwise cover -/

/-- The exact range of the determinant-corrected sampler. -/
def determinantCorrectedProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  determinantCorrection d hd '' processSupport d m A x

theorem isCompact_determinantCorrectedProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact (determinantCorrectedProcessSupport d m hd A x) := by
  exact (isCompact_samplerRange d m A x).image
    (continuous_determinantCorrection d hd)

theorem measurableSet_determinantCorrectedProcessSupport
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet (determinantCorrectedProcessSupport d m hd A x) :=
  (isCompact_determinantCorrectedProcessSupport d m hd A x).isClosed.measurableSet

/-- The corrected law assigns mass one to its exact corrected range. -/
theorem determinantCorrectedProcessLaw_processSupport_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedProcessLaw d m hd A x :
      Measure (OrthogonalMatrix (d + 1)))
        (determinantCorrectedProcessSupport d m hd A x) = 1 := by
  rw [determinantCorrectedProcessLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_determinantCorrection d hd)
      (measurableSet_determinantCorrectedProcessSupport d m hd A x)]
  apply le_antisymm prob_le_one
  rw [← processLaw_samplerRange_eq_one d m A x]
  apply measure_mono
  intro U hU
  exact ⟨U, hU, rfl⟩

/-- Corrected versions of all concrete grid centers. -/
def determinantCorrectedProcessGridCenters
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Finset (OrthogonalMatrix (d + 1)) := by
  classical
  exact Finset.univ.image (fun g : ProcessGridIndex d m q ↦
    determinantCorrection d hd (processGridCenter d m q A x g))

theorem card_determinantCorrectedProcessGridCenters_le
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedProcessGridCenters d m q hd A x).card ≤
      Nat.factorial (d + 1) ^ m * q ^ (m * d) := by
  classical
  calc
    (determinantCorrectedProcessGridCenters d m q hd A x).card ≤
        (Finset.univ : Finset (ProcessGridIndex d m q)).card := by
      exact Finset.card_image_le
    _ = Fintype.card (ProcessGridIndex d m q) := Finset.card_univ
    _ = Nat.factorial (d + 1) ^ m * q ^ (m * d) :=
      card_processGridIndex d m q

/-- The original gridding argument preserves parity branch-by-branch, so
correction does not enlarge its covering radius or its cardinality. -/
theorem determinantCorrectedProcessGridCenters_isNet
    (d m q : ℕ) [NeZero q] (hd : 1 ≤ d) (hq : 0 < q) {C : ℝ}
    (hLip : AdjacentSweepSupLipschitz d C)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∀ y ∈ determinantCorrectedProcessSupport d m hd A x,
      ∃ z ∈ determinantCorrectedProcessGridCenters d m q hd A x,
        z ∈ determinantCorrectedProcessSupport d m hd A x ∧
        normalizedDistance y z ≤
          (m : ℝ) * (C * (Real.pi / q)) := by
  classical
  rintro y ⟨y₀, ⟨omega, rfl⟩, rfl⟩
  obtain ⟨g, hcoord, hperm⟩ :=
    exists_processGridRandomness_approx d m q hq omega
  let omega' : ProcessRandomness d m := processGridRandomness d m q g
  let z₀ : OrthogonalMatrix (d + 1) := processGridCenter d m q A x g
  refine ⟨determinantCorrection d hd z₀, ?_, ?_, ?_⟩
  · exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩
  · refine ⟨z₀, ?_, rfl⟩
    exact processGridCenter_mem_support d m q A x g
  · rw [normalizedDistance_determinantCorrection_eq_of_parity_eq d hd]
    · exact normalizedDistance_processOutput_le_of_sup d m hLip A x
        omega omega' hcoord (fun t ↦ (hperm t).symm)
    · exact orthogonalMatrixParity_processOutput_eq_of_permutations_eq
        d m A x omega omega' (fun t ↦ (hperm t).symm)

/-- Exact corrected analogue of the manuscript's finite support cover. -/
theorem exists_determinantCorrectedProcessSupport_cover
    (d : ℕ) (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m *
        coverGridSize m delta ^ (m * d) ∧
      (∀ z ∈ Z, z ∈ determinantCorrectedProcessSupport d m hd A x) ∧
      ∀ y ∈ determinantCorrectedProcessSupport d m hd A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  classical
  let q := coverGridSize m delta
  have hq : 0 < q := coverGridSize_pos hm hdelta
  let _ : NeZero q := ⟨hq.ne'⟩
  let Z := determinantCorrectedProcessGridCenters d m q hd A x
  refine ⟨Z, card_determinantCorrectedProcessGridCenters_le d m q hd A x,
    ?_, ?_⟩
  · intro z hz
    dsimp only [Z, determinantCorrectedProcessGridCenters] at hz
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨processGridCenter d m q A x g,
      processGridCenter_mem_support d m q A x g, rfl⟩
  · intro y hy
    obtain ⟨z, hz, _, hdist⟩ :=
      determinantCorrectedProcessGridCenters_isNet d m q hd hq
        (adjacentSweepSupLipschitz_sharp d (by omega)) A x y hy
    exact ⟨z, hz, hdist.trans (coverGridSize_radius_le hm hdelta)⟩

/-- The corrected `1/4`-net has exactly the manuscript's original cardinal
upper bound. -/
theorem exists_determinantCorrectedProcessSupport_cover_one_div_four
    (d : ℕ) (hd : 1 ≤ d) {m : ℕ} (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m * (40 * m) ^ (m * d) ∧
      (∀ z ∈ Z, z ∈ determinantCorrectedProcessSupport d m hd A x) ∧
      ∀ y ∈ determinantCorrectedProcessSupport d m hd A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ (1 / 4 : ℝ) := by
  obtain ⟨Z, hcard, hZS, hnet⟩ :=
    exists_determinantCorrectedProcessSupport_cover d hd hm
      (by norm_num : (0 : ℝ) < 1 / 4) A x
  refine ⟨Z, hcard.trans ?_, hZS, hnet⟩
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (coverGridSize_one_div_four_le m) (m * d))

/-- The corrected realization has the same `sqrt 2` chord/intrinsic
comparison as the uncorrected component realization. -/
theorem edist_determinantCorrectedRealization_le
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    edist (determinantCorrectedRealization d hd sigma U)
        (determinantCorrectedRealization d hd sigma V) ≤
      (sqrtTwoNNReal : ℝ≥0∞) * edist U V := by
  rw [determinantCorrectedRealization, determinantCorrectedRealization,
    edist_determinantCorrection_eq_of_parity_eq d hd _ _
      (by rw [orthogonalMatrixParity_componentParityDecodeRealization,
        orthogonalMatrixParity_componentParityDecodeRealization])]
  exact edist_componentParityDecodeRealization_le d hd sigma U V

/-! ## Pushforward of Haar -/

/-- On a fixed label, determinant correction is the Haar-preserving sandwich
`U ↦ J_sigma U J_sigma` on the determinant-one component. -/
theorem determinantCorrectedRealization_eq_componentSandwich
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool)
    (U : OrthogonalDetComponent (d + 1) 1) :
    determinantCorrectedRealization d hd sigma U =
      (componentSandwich
        (componentParityReflection d hd sigma)
        (componentParityReflection d hd sigma)
        (by
          rw [componentParityReflection_det]
          cases sigma <;> norm_num [componentParitySign]) U).1 := by
  rw [determinantCorrectedRealization,
    determinantCorrection_componentParityDecodeRealization]
  apply Subtype.ext
  change
    (componentParityReflection d hd sigma).1 *
        (U.1.1 * (componentParityReflection d hd sigma).1) =
      ((componentParityReflection d hd sigma).1 * U.1.1) *
        (componentParityReflection d hd sigma).1
  rw [Matrix.mul_assoc]

/-- Every determinant conditional is carried by `C` to conditional Haar on
the determinant-one component. -/
theorem componentHaar_map_determinantCorrectedRealization
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    (haarProbability (OrthogonalDetComponent (d + 1) 1)).map
        (measurable_determinantCorrectedRealization d hd sigma).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  let J := componentParityReflection d hd sigma
  have hdet : J.1.det * J.1.det = 1 := by
    dsimp [J]
    rw [componentParityReflection_det]
    cases sigma <;> norm_num [componentParitySign]
  let S : OrthogonalDetComponent (d + 1) 1 →
      OrthogonalDetComponent (d + 1) 1 := componentSandwich J J hdet
  have hS : Measurable S := measurable_componentSandwich J J hdet
  have hfun : determinantCorrectedRealization d hd sigma =
      componentParityDecodeRealization d hd false ∘ S := by
    funext U
    rw [determinantCorrectedRealization_eq_componentSandwich]
    dsimp [S, J, componentParityDecodeRealization]
    rw [componentParityReflection_false, mul_one]
  have hhaar := congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_sandwich J J hdet)
  simp only [ProbabilityMeasure.toMeasure_map] at hhaar
  apply ProbabilityMeasure.toMeasure_injective
  simp only [specialOrthogonalHaarAmbient, decodedComponentHaar,
    ProbabilityMeasure.toMeasure_map]
  rw [hfun]
  rw [← Measure.map_map
    (measurable_componentParityDecodeRealization d hd false) hS]
  rw [hhaar]

/-- The correction of either decoded conditional Haar law is `SO` Haar. -/
theorem decodedComponentHaar_map_determinantCorrection
    (d : ℕ) (hd : 1 ≤ d) (sigma : Bool) :
    (decodedComponentHaar d hd sigma).map
        (measurable_determinantCorrection d hd).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [decodedComponentHaar, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_determinantCorrection d hd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  change Measure.map (determinantCorrectedRealization d hd sigma)
      (haarProbability (OrthogonalDetComponent (d + 1) 1) :
        Measure (OrthogonalDetComponent (d + 1) 1)) = _
  exact congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_determinantCorrectedRealization d hd sigma)

/-- `C_# H_d = H_{d,+}`: pushing full orthogonal Haar through the
determinant correction gives conditional determinant-one Haar. -/
theorem orthogonalHaar_map_determinantCorrection
    (d : ℕ) (hd : 1 ≤ d) :
    (haarProbability (OrthogonalMatrix (d + 1))).map
        (measurable_determinantCorrection d hd).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  rw [← orthogonalHaarFromComponents_eq_haar d hd]
  rw [orthogonalHaarFromComponents,
    probabilityMixture_map ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum (decodedComponentHaar d hd)
      (measurable_determinantCorrection d hd)]
  rw [show (fun sigma ↦
      (decodedComponentHaar d hd sigma).map
        (measurable_determinantCorrection d hd).aemeasurable) =
      fun _ ↦ specialOrthogonalHaarAmbient d hd by
    funext sigma
    exact decodedComponentHaar_map_determinantCorrection d hd sigma]
  exact probabilityMixture_const ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum (specialOrthogonalHaarAmbient d hd)

/-- In matrix order two, one adjacent sweep already gives exact
determinant-one Haar after correction. -/
theorem determinantCorrectedProcessLaw_one_eq_specialOrthogonalHaar
    (m : ℕ) (hm : 1 ≤ m)
    (A : Fin (m + 1) → OrthogonalMatrix 2)
    (x : OrthogonalMatrix 2) :
    determinantCorrectedProcessLaw 1 m (by omega) A x =
      specialOrthogonalHaarAmbient 1 (by omega) := by
  unfold determinantCorrectedProcessLaw
  simpa only [processLaw_one_eq_haarProbability m hm A x] using
    (orthogonalHaar_map_determinantCorrection 1 (by omega))

/-- The corrected process is supported on determinant-one matrices. -/
theorem determinantCorrectedProcessLaw_det_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedProcessLaw d m hd A x :
      Measure (OrthogonalMatrix (d + 1)))
        {U | U.1.det = 1} = 1 := by
  rw [determinantCorrectedProcessLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_determinantCorrection d hd)]
  · rw [show determinantCorrection d hd ⁻¹' {U | U.1.det = 1} = Set.univ by
      ext U
      change (determinantCorrection d hd U).1.det = 1 ↔ U ∈ Set.univ
      rw [determinantCorrection_det]
      simp]
    exact measure_univ
  · exact isClosed_eq continuous_subtype_val.matrix_det continuous_const |>.measurableSet

/-! ## The universal `sqrt 2` cap on `SO(n)` -/

/-- The diagonal orthogonal reflection which changes the sign of one
coordinate and fixes all the others. -/
def coordinateReflection {n : ℕ} (j : Fin n) : OrthogonalMatrix n := by
  refine ⟨Matrix.diagonal (fun i ↦ if i = j then (-1 : ℝ) else 1), ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i k
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all

@[simp]
theorem coordinateReflection_det {n : ℕ} (j : Fin n) :
    (coordinateReflection j).1.det = -1 := by
  change (Matrix.diagonal (fun i : Fin n ↦
    if i = j then (-1 : ℝ) else 1)).det = -1
  rw [Matrix.det_diagonal, Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

theorem coordinateReflection_mul_apply_of_ne {n : ℕ}
    (j i k : Fin n) (hij : i ≠ j) (U : OrthogonalMatrix n) :
    (coordinateReflection j * U).1 i k = U.1 i k := by
  classical
  change ∑ l, Matrix.diagonal
      (fun q : Fin n ↦ if q = j then (-1 : ℝ) else 1) i l * U.1 l k =
    U.1 i k
  rw [Finset.sum_eq_single i]
  · simp [hij]
  · intro l _ hli
    simp [hli.symm]
  · simp

/-- A coordinate reflection outside `S` preserves the event imposing
diagonal lower bounds at the coordinates in `S`. -/
theorem coordinateReflection_preimage_diagonalCapEvent {n : ℕ}
    (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) (a : ℝ) :
    (fun U : OrthogonalMatrix n ↦ coordinateReflection j * U) ⁻¹'
        diagonalCapEvent S a = diagonalCapEvent S a := by
  ext U
  simp only [Set.mem_preimage, diagonalCapEvent, Set.mem_setOf_eq]
  constructor <;> intro h i hi
  · simpa [coordinateReflection_mul_apply_of_ne j i i (by
      intro hij
      subst i
      exact hj hi)] using h i hi
  · simpa [coordinateReflection_mul_apply_of_ne j i i (by
      intro hij
      subst i
      exact hj hi)] using h i hi

/-- On every proper diagonal-cap event, the two determinant conditionals
have equal mass: reflect one coordinate not mentioned by the event. -/
theorem decodedComponentHaar_true_apply_diagonalCapEvent_eq_false
    (d : ℕ) (hd : 1 ≤ d) (S : Finset (Fin (d + 1)))
    (hS : S ≠ Finset.univ) (a : ℝ) :
    (decodedComponentHaar d hd true :
        Measure (OrthogonalMatrix (d + 1))) (diagonalCapEvent S a) =
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (diagonalCapEvent S a) := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), j ∉ S := by
    by_contra h
    push_neg at h
    exact hS (Finset.eq_univ_iff_forall.mpr h)
  let D : OrthogonalMatrix (d + 1) := coordinateReflection j
  have hD : D.1.det = componentParitySign true := by
    simp [D, componentParitySign]
  have hmap := congrArg ProbabilityMeasure.toMeasure
    (decodedComponentHaar_map_mul_left d hd D true false hD)
  have happ := congrArg
    (fun μ : Measure (OrthogonalMatrix (d + 1)) ↦
      μ (diagonalCapEvent S a)) hmap
  simp only [ProbabilityMeasure.toMeasure_map, Bool.true_xor,
    Bool.not_false] at happ
  rw [Measure.map_apply (measurable_const_mul D)
    (measurableSet_diagonalCapEvent S a)] at happ
  rw [show (fun U : OrthogonalMatrix (d + 1) ↦ D * U) ⁻¹'
      diagonalCapEvent S a = diagonalCapEvent S a by
    simpa [D] using coordinateReflection_preimage_diagonalCapEvent S j hj a] at happ
  simpa [specialOrthogonalHaarAmbient] using happ.symm

/-- Conditional determinant-one Haar and full orthogonal Haar agree on
every proper diagonal-cap event. -/
theorem specialOrthogonalHaarAmbient_diagonalCapEvent_eq_orthogonalHaar
    (d : ℕ) (hd : 1 ≤ d) (S : Finset (Fin (d + 1)))
    (hS : S ≠ Finset.univ) (a : ℝ) :
    (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (diagonalCapEvent S a) =
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) (diagonalCapEvent S a) := by
  rw [← orthogonalHaarFromComponents_eq_haar d hd]
  have heq := decodedComponentHaar_true_apply_diagonalCapEvent_eq_false
    d hd S hS a
  simp only [orthogonalHaarFromComponents, probabilityMixture_toMeasure,
    Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
    Fintype.univ_bool, Finset.sum_insert, Finset.mem_singleton,
    Bool.true_eq_false, not_false_eq_true, Finset.sum_singleton,
    ParityCouplingKernel.fairWeight]
  rw [Measure.add_apply]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [heq]
  simp only [specialOrthogonalHaarAmbient]
  rw [← add_mul]
  have hhalf :
      (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) + ↑(1 / 2 : ℝ≥0) = 1 := by
    rw [← ENNReal.coe_add]
    norm_num
  rw [hhalf, one_mul]

/-- The trace-event union bound is unchanged for determinant-one Haar.
Only proper diagonal-cap events occur because the selected index has size
strictly below the matrix order. -/
theorem specialOrthogonalHaarAmbient_traceThresholdEvent_le_unionBound
    (d : ℕ) (hd : 1 ≤ d) {t a : ℝ}
    (hat : a < t) (ht1 : t < 1) (ha0 : 0 < a) (ha1 : a < 1) :
    (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))
        (traceThresholdEvent (d + 1) t) ≤
      ENNReal.ofReal (haarTraceUnionBound (d + 1) t a) := by
  classical
  let k := haarSmallBallIndex (d + 1) t a
  let P : Finset (Finset (Fin (d + 1))) :=
    Finset.powersetCard k Finset.univ
  have hklt : k < d + 1 := by
    exact haarSmallBallIndex_lt_dimension (by omega) hat.le ht1 ha1
  have hk : k ≤ d + 1 := hklt.le
  have hPcard : P.card ≤ 2 ^ (d + 1) := by
    calc
      P.card = Nat.choose (d + 1) k := by simp [P]
      _ ≤ 2 ^ (d + 1) := Nat.choose_le_two_pow (d + 1) k
  have hfullcap : HasHaarColumnCapBound
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) a :=
    orthogonalHaar_hasHaarColumnCapBound ha0 ha1
  calc
    (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))
        (traceThresholdEvent (d + 1) t) ≤
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))
        (⋃ S ∈ P, diagonalCapEvent S a) :=
      measure_mono (by
        simpa only [P, k] using
          traceThresholdEvent_subset_iUnion_diagonalCapEvent
            (n := d + 1) (t := t) (a := a) ha1)
    _ ≤ ∑ S ∈ P,
        (specialOrthogonalHaarAmbient d hd :
          Measure (OrthogonalMatrix (d + 1))) (diagonalCapEvent S a) :=
      measure_biUnion_finset_le P (fun S ↦ diagonalCapEvent S a)
    _ = ∑ S ∈ P,
        (haarProbability (OrthogonalMatrix (d + 1)) :
          Measure (OrthogonalMatrix (d + 1))) (diagonalCapEvent S a) := by
      apply Finset.sum_congr rfl
      intro S hSP
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hSP).2
      have hSne : S ≠ Finset.univ := by
        intro hS
        have : d + 1 = k := by
          simpa [hS] using hScard
        omega
      exact specialOrthogonalHaarAmbient_diagonalCapEvent_eq_orthogonalHaar
        d hd S hSne a
    _ ≤ ∑ _S ∈ P,
        ENNReal.ofReal (diagonalCapProduct (d + 1) k a) := by
      apply Finset.sum_le_sum
      intro S hSP
      have hScard := (Finset.mem_powersetCard.mp hSP).2
      simpa only [hScard] using hfullcap S
    _ = (P.card : ℝ≥0∞) *
        ENNReal.ofReal (diagonalCapProduct (d + 1) k a) := by simp
    _ ≤ (2 ^ (d + 1) : ℝ≥0∞) *
        ENNReal.ofReal (diagonalCapProduct (d + 1) k a) := by
      have hpenn : (P.card : ℝ≥0∞) ≤ (2 ^ (d + 1) : ℝ≥0∞) := by
        exact_mod_cast hPcard
      exact mul_le_mul_of_nonneg_right hpenn (by positivity)
    _ = ENNReal.ofReal (haarTraceUnionBound (d + 1) t a) := by
      rw [two_pow_mul_diagonalCapProduct hk]
      rfl

/-- Left invariance of conditional `SO` Haar moves a normalized ball with
an `SO` center to the identity. -/
theorem specialOrthogonalHaarAmbient_normalizedBallEvent_eq_one
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1))
    (hV : V.1.det = 1) (R : ℝ) :
    (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent V R) =
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent 1 R) := by
  rw [show normalizedBallEvent V R =
      (fun U : OrthogonalMatrix (d + 1) ↦ V⁻¹ * U) ⁻¹'
        normalizedBallEvent 1 R by
    ext U
    change normalizedDistance U V ≤ R ↔
      normalizedDistance (V⁻¹ * U) 1 ≤ R
    have hdist : normalizedDistance (V⁻¹ * U) 1 =
        normalizedDistance U V := by
      simpa using normalizedDistance_mul_left V⁻¹ U V
    rw [hdist]]
  have hVinv : (V⁻¹).1.det = 1 := by
    have hmul : (V⁻¹).1.det * V.1.det = 1 := by
      rw [← Matrix.det_mul]
      change (V⁻¹ * V).1.det = 1
      simp
    simpa [hV] using hmul
  have hVinv' : (V⁻¹).1.det = componentParitySign false := by
    simpa [componentParitySign] using hVinv
  have hmap := congrArg ProbabilityMeasure.toMeasure
    (decodedComponentHaar_map_mul_left d hd V⁻¹ false false hVinv')
  have happ := congrArg
    (fun μ : Measure (OrthogonalMatrix (d + 1)) ↦
      μ (normalizedBallEvent 1 R)) hmap
  simp only [ProbabilityMeasure.toMeasure_map, Bool.false_xor] at happ
  rw [Measure.map_apply (measurable_const_mul V⁻¹)
    (measurableSet_normalizedBallEvent 1 R)] at happ
  simpa [specialOrthogonalHaarAmbient] using happ

/-- The manuscript's Haar small-ball estimate, with exactly the same
constant, for conditional determinant-one Haar and any determinant-one
center. -/
theorem specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1))
    (hV : V.1.det = 1) {R a : ℝ}
    (hR0 : 0 < R) (hRlt : R < Real.sqrt 2)
    (ha0 : 0 < a) (haR : a < 1 - R ^ 2 / 2) :
    (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent V R) ≤
      haarSmallBallBound (d + 1) R a := by
  rw [specialOrthogonalHaarAmbient_normalizedBallEvent_eq_one d hd V hV R]
  have hsqrt : Real.sqrt (2 : ℝ) ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hRsq : R ^ 2 < Real.sqrt (2 : ℝ) ^ 2 :=
    (sq_lt_sq₀ hR0.le (Real.sqrt_nonneg _)).2 hRlt
  rw [hsqrt] at hRsq
  have ht0 : 0 < 1 - R ^ 2 / 2 := by nlinarith
  have ht1 : 1 - R ^ 2 / 2 < 1 := by
    nlinarith [sq_pos_of_pos hR0]
  have ha1 : a < 1 := by linarith
  calc
    (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) (normalizedBallEvent 1 R) ≤
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))
        (traceThresholdEvent (d + 1) (1 - R ^ 2 / 2)) :=
      measure_mono
        (normalizedBallEvent_one_subset_traceThresholdEvent (by omega) R)
    _ ≤ haarTraceSmallBallBound (d + 1) (1 - R ^ 2 / 2) a := by
      apply le_min prob_le_one
      exact specialOrthogonalHaarAmbient_traceThresholdEvent_le_unionBound
        d hd haR ht1 ha0 ha1
    _ = haarSmallBallBound (d + 1) R a := rfl

/-- Rotation by `π` in the `(i,k)` plane.  It lies in `SO(n)` and negates
rows `i` and `k`. -/
def specialOrthogonalRowFlip {n : ℕ} (i k : Fin n) (hik : i ≠ k) :
    OrthogonalMatrix n :=
  angleOrthogonal i k hik (Real.pi : Real.Angle)

@[simp]
theorem specialOrthogonalRowFlip_det {n : ℕ} (i k : Fin n) (hik : i ≠ k) :
    (specialOrthogonalRowFlip i k hik).1.det = 1 :=
  angleCoordRot_det i k hik (Real.pi : Real.Angle)

@[simp]
theorem specialOrthogonalRowFlip_mul_apply_left {n : ℕ}
    (i k : Fin n) (hik : i ≠ k) (U : OrthogonalMatrix n) (j : Fin n) :
    (specialOrthogonalRowFlip i k hik * U).1 i j = -U.1 i j := by
  classical
  change ∑ l, angleCoordRot i k (Real.pi : Real.Angle) i l * U.1 l j =
    -U.1 i j
  rw [angleCoordRot, Real.Angle.sin_coe_pi, Real.Angle.cos_coe_pi,
    E_sq i k hik]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.single_apply, hik.symm, ↓reduceIte, neg_add_rev, neg_one_mul,
    neg_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [Matrix.one_apply, hli.symm]
  · simp

/-- Conditional determinant-one Haar is invariant under every ambient left
translation whose determinant is one. -/
theorem specialOrthogonalHaarAmbient_map_mul_left
    (d : ℕ) (hd : 1 ≤ d) (G : OrthogonalMatrix (d + 1))
    (hG : G.1.det = 1) :
    (specialOrthogonalHaarAmbient d hd).map
        (measurable_const_mul G).aemeasurable =
      specialOrthogonalHaarAmbient d hd := by
  have hG' : G.1.det = componentParitySign false := by simpa using hG
  simpa [specialOrthogonalHaarAmbient] using
    decodedComponentHaar_map_mul_left d hd G false false hG'

theorem integrable_specialOrthogonalHaarAmbient_entry
    (d : ℕ) (hd : 1 ≤ d) (i j : Fin (d + 1)) :
    Integrable (fun U : OrthogonalMatrix (d + 1) ↦ U.1 i j)
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) := by
  have hcont : Continuous
      (fun U : OrthogonalMatrix (d + 1) ↦ U.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  apply Integrable.of_bound hcont.aestronglyMeasurable 1
  filter_upwards with U
  simpa using entry_norm_bound_of_unitary U.2 i j

/-- Every entry has conditional-`SO` Haar mean zero when the matrix order is
at least two. -/
theorem integral_specialOrthogonalHaarAmbient_entry_eq_zero
    (d : ℕ) (hd : 1 ≤ d) (i j : Fin (d + 1)) :
    (∫ U : OrthogonalMatrix (d + 1), U.1 i j
      ∂(specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))) = 0 := by
  letI : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨k, hki⟩ := exists_ne i
  have hik : i ≠ k := hki.symm
  let G : OrthogonalMatrix (d + 1) := specialOrthogonalRowFlip i k hik
  have hmap := congrArg ProbabilityMeasure.toMeasure
    (specialOrthogonalHaarAmbient_map_mul_left d hd G (by simp [G]))
  have hmp : MeasurePreserving (fun U : OrthogonalMatrix (d + 1) ↦ G * U)
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) := by
    refine ⟨measurable_const_mul G, ?_⟩
    simpa only [ProbabilityMeasure.toMeasure_map] using hmap
  have h := hmp.integral_comp
    (MeasurableEquiv.mulLeft G).measurableEmbedding
    (fun U : OrthogonalMatrix (d + 1) ↦ U.1 i j)
  simp_rw [show ∀ U : OrthogonalMatrix (d + 1),
      (G * U).1 i j = -U.1 i j by
        intro U
        exact specialOrthogonalRowFlip_mul_apply_left i k hik U j] at h
  rw [integral_neg] at h
  exact neg_eq_self.mp h

/-- The Frobenius cross term against a fixed orthogonal matrix is integrable
under determinant-one Haar. -/
theorem integrable_specialOrthogonalHaarAmbient_cross
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1)) :
    Integrable
      (fun U : OrthogonalMatrix (d + 1) ↦
        ∑ i, ∑ j, U.1 i j * V.1 i j)
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) := by
  apply integrable_finsetSum Finset.univ
  intro i _
  apply integrable_finsetSum Finset.univ
  intro j _
  exact (integrable_specialOrthogonalHaarAmbient_entry d hd i j).mul_const
    (V.1 i j)

/-- Squared Frobenius distance from a fixed point is integrable under
determinant-one Haar. -/
theorem integrable_frobeniusSq_sub_specialOrthogonalHaarAmbient
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1)) :
    Integrable
      (fun U : OrthogonalMatrix (d + 1) ↦ frobeniusSq (U.1 - V.1))
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) := by
  have hmodel : Integrable
      (fun U : OrthogonalMatrix (d + 1) ↦
        2 * ((d + 1 : ℕ) : ℝ) -
          2 * ∑ i, ∑ j, U.1 i j * V.1 i j)
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) :=
    (integrable_const _).sub
      ((integrable_specialOrthogonalHaarAmbient_cross d hd V).const_mul 2)
  exact hmodel.congr (Filter.Eventually.of_forall fun U ↦
    (frobeniusSq_sub_orthogonal U V).symm)

/-- The determinant-one Haar mean squared Frobenius distance from every
fixed orthogonal matrix is `2(d+1)`. -/
theorem integral_frobeniusSq_sub_specialOrthogonalHaarAmbient
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1)) :
    (∫ U : OrthogonalMatrix (d + 1), frobeniusSq (U.1 - V.1)
      ∂(specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))) =
      2 * ((d + 1 : ℕ) : ℝ) := by
  let μ : Measure (OrthogonalMatrix (d + 1)) :=
    specialOrthogonalHaarAmbient d hd
  have hterm (i j : Fin (d + 1)) :
      Integrable (fun U : OrthogonalMatrix (d + 1) ↦ U.1 i j * V.1 i j) μ :=
    (integrable_specialOrthogonalHaarAmbient_entry d hd i j).mul_const
      (V.1 i j)
  have hrow (i : Fin (d + 1)) :
      Integrable (fun U : OrthogonalMatrix (d + 1) ↦
        ∑ j, U.1 i j * V.1 i j) μ := by
    simpa only using integrable_finsetSum Finset.univ (fun j _ ↦ hterm i j)
  have hsum : Integrable
      (fun U : OrthogonalMatrix (d + 1) ↦
        ∑ i, ∑ j, U.1 i j * V.1 i j) μ :=
    integrable_specialOrthogonalHaarAmbient_cross d hd V
  have hcross :
      (∫ U : OrthogonalMatrix (d + 1),
        (∑ i, ∑ j, U.1 i j * V.1 i j) ∂μ) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hrow i)]
    apply Finset.sum_eq_zero
    intro i _
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hterm i j)]
    apply Finset.sum_eq_zero
    intro j _
    rw [integral_mul_const,
      integral_specialOrthogonalHaarAmbient_entry_eq_zero, zero_mul]
  calc
    (∫ U : OrthogonalMatrix (d + 1), frobeniusSq (U.1 - V.1) ∂μ) =
        ∫ U : OrthogonalMatrix (d + 1),
          (2 * ((d + 1 : ℕ) : ℝ) -
            2 * ∑ i, ∑ j, U.1 i j * V.1 i j) ∂μ := by
      apply integral_congr_ae
      filter_upwards with U
      exact frobeniusSq_sub_orthogonal U V
    _ = 2 * ((d + 1 : ℕ) : ℝ) := by
      rw [integral_sub (integrable_const _) (hsum.const_mul 2),
        integral_const, integral_const_mul, hcross, mul_zero, sub_zero]
      have hμ : μ Set.univ = 1 := by
        change (specialOrthogonalHaarAmbient d hd :
          Measure (OrthogonalMatrix (d + 1))) Set.univ = 1
        exact measure_univ
      rw [Measure.real_def, hμ]
      norm_num

/-- Exact extended nonnegative second moment under determinant-one Haar. -/
theorem lintegral_edist_sq_specialOrthogonalHaarAmbient
    (d : ℕ) (hd : 1 ≤ d) (V : OrthogonalMatrix (d + 1)) :
    (∫⁻ U : OrthogonalMatrix (d + 1), edist V U ^ 2
      ∂(specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1)))) =
      ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ)) := by
  have hpoint (U : OrthogonalMatrix (d + 1)) :
      edist V U ^ 2 = ENNReal.ofReal (frobeniusSq (U.1 - V.1)) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
    congr 1
    rw [dist_comm, Subtype.dist_eq, dist_eq_norm, frobenius_norm_sq]
  simp_rw [hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_frobeniusSq_sub_specialOrthogonalHaarAmbient d hd V)
    (Filter.Eventually.of_forall fun U ↦ frobeniusSq_nonneg (U.1 - V.1))]
  rw [integral_frobeniusSq_sub_specialOrthogonalHaarAmbient]

/-- The product coupling with determinant-one Haar has exact quadratic cost
`2(d+1)`. -/
theorem pCost_product_specialOrthogonalHaarAmbient_two
    (d : ℕ) (hd : 1 ≤ d)
    (μ : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    (Coupling.product μ (specialOrthogonalHaarAmbient d hd)).pCost 2 =
      ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ)) := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ 2 ∂
      (μ : Measure (OrthogonalMatrix (d + 1))).prod
        (specialOrthogonalHaarAmbient d hd :
          Measure (OrthogonalMatrix (d + 1)))) = _
  rw [lintegral_prod _
    (measurable_edist_sq_orthogonal (d + 1)).aemeasurable]
  simp_rw [lintegral_edist_sq_specialOrthogonalHaarAmbient]
  have hμ : (μ : Measure (OrthogonalMatrix (d + 1))) Set.univ = 1 :=
    measure_univ
  rw [lintegral_const, hμ, mul_one]

/-- Independent-coupling Frobenius bound against determinant-one Haar. -/
theorem wasserstein_two_specialOrthogonalHaarAmbient_le_independent
    (d : ℕ) (hd : 1 ≤ d)
    (μ : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    wasserstein 2 μ (specialOrthogonalHaarAmbient d hd) ≤
      (ENNReal.ofReal (2 * ((d + 1 : ℕ) : ℝ))) ^ ((2 : ℝ)⁻¹) := by
  simpa [pCost_product_specialOrthogonalHaarAmbient_two] using
    wasserstein_le_of_coupling 2 (by norm_num) <|
      Coupling.product μ (specialOrthogonalHaarAmbient d hd)

/-- Every ambient law lies within `sqrt 2`, in normalized quadratic
Wasserstein distance, of determinant-one Haar. -/
theorem normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
    (d : ℕ) (hd : 1 ≤ d)
    (μ : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    normalizedWasserstein 2 (d + 1) μ
        (specialOrthogonalHaarAmbient d hd) ≤
      ENNReal.ofReal (Real.sqrt 2) := by
  rw [← independent_normalized_cost_eq_sqrt_two (by omega : 0 < d + 1)]
  exact ENNReal.div_le_div_right
    (wasserstein_two_specialOrthogonalHaarAmbient_le_independent d hd μ) _

/-! ## Exact corrected endpoints of the matched process -/

theorem MatchedComponentPair.realizedLeft_map_determinantCorrection
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    (L.realizedLeft (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd)).map
        (measurable_determinantCorrection d hd).aemeasurable =
      L.realizedLeft (determinantCorrectedRealization d hd)
        (measurable_determinantCorrectedRealization d hd) := by
  unfold MatchedComponentPair.realizedLeft
  rw [probabilityMixture_map L.weight L.weight_sum _
    (measurable_determinantCorrection d hd)]
  congr 1
  funext sigma
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_determinantCorrection d hd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rfl

theorem MatchedComponentPair.realizedRight_map_determinantCorrection
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    (L.realizedRight (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd)).map
        (measurable_determinantCorrection d hd).aemeasurable =
      L.realizedRight (determinantCorrectedRealization d hd)
        (measurable_determinantCorrectedRealization d hd) := by
  unfold MatchedComponentPair.realizedRight
  rw [probabilityMixture_map L.weight L.weight_sum _
    (measurable_determinantCorrection d hd)]
  congr 1
  funext sigma
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_determinantCorrection d hd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rfl

/-- The corrected left realization of the concrete matched component process
is exactly the law of `C(X_m)`. -/
theorem processComponentPair_correctedRealizedLeft_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).realizedLeft
        (determinantCorrectedRealization d hd)
        (measurable_determinantCorrectedRealization d hd) =
      determinantCorrectedProcessLaw d m hd A x := by
  rw [← (processComponentPair d m hd A x).realizedLeft_map_determinantCorrection
    d hd]
  rw [processComponentPair_realizedLeft_eq_processLaw]
  rfl

/-- At positive depth the corrected comparison realization is conditional
Haar on `SO(d+1)`. -/
theorem processComponentPair_correctedRealizedRight_eq
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).realizedRight
        (determinantCorrectedRealization d hd)
        (measurable_determinantCorrectedRealization d hd) =
      specialOrthogonalHaarAmbient d hd := by
  rw [← (processComponentPair d m hd A x).realizedRight_map_determinantCorrection
    d hd]
  rw [processComponentPair_realizedRight_eq_haar d m hd hm A x]
  exact orthogonalHaar_map_determinantCorrection d hd

/-! ## Quadratic Wasserstein upper bound -/

/-- After determinant correction and Frobenius normalization, the same
component comparison factor `sqrt (2/n)` applies. -/
theorem normalizedWasserstein_determinantCorrectedRealization_le
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    normalizedWasserstein 2 (d + 1)
        (L.realizedLeft (determinantCorrectedRealization d hd)
          (measurable_determinantCorrectedRealization d hd))
        (L.realizedRight (determinantCorrectedRealization d hd)
          (measurable_determinantCorrectedRealization d hd)) ≤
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
      L (determinantCorrectedRealization d hd)
      (measurable_determinantCorrectedRealization d hd)
      sqrtTwoNNReal
      (fun sigma U V ↦
        edist_determinantCorrectedRealization_le d hd sigma U V)
  calc
    wasserstein 2
          (L.realizedLeft (determinantCorrectedRealization d hd)
            (measurable_determinantCorrectedRealization d hd))
          (L.realizedRight (determinantCorrectedRealization d hd)
            (measurable_determinantCorrectedRealization d hd)) /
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
            L.wasserstein := by
              simp only [div_eq_mul_inv]
              ac_rfl
        _ = ENNReal.ofReal
              (Real.sqrt 2 / Real.sqrt (d + 1 : ℕ)) *
            L.wasserstein := by
              rw [ENNReal.ofReal_div_of_pos hsqrtn]
        _ = ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            L.wasserstein := by
              congr 2
              rw [normalizedComparisonFactor,
                ← Real.sqrt_div (by positivity)]

/-- Exact component endpoints plus contraction imply the manuscript's
determinant-corrected sharp-rate bound. -/
theorem determinantCorrected_normalized_rate_bound_of_component_facts
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : (correctedComponentParityCouplingKernel d hd).Contracts
      (contractionRateNNReal (d + 1)))
    (hdiameter : ∀ U V : OrthogonalDetComponent (d + 1) 1,
      edist U V ≤ ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m hd A x)
        (specialOrthogonalHaarAmbient d hd) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  rw [← processComponentPair_correctedRealizedLeft_eq d m hd A x,
    ← processComponentPair_correctedRealizedRight_eq d m hd hm A x]
  calc
    normalizedWasserstein 2 (d + 1)
        ((processComponentPair d m hd A x).realizedLeft
          (determinantCorrectedRealization d hd)
          (measurable_determinantCorrectedRealization d hd))
        ((processComponentPair d m hd A x).realizedRight
          (determinantCorrectedRealization d hd)
          (measurable_determinantCorrectedRealization d hd)) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (processComponentPair d m hd A x).wasserstein :=
      normalizedWasserstein_determinantCorrectedRealization_le d hd _
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (processComponentPair_wasserstein_le_of d m hd A x
          hcontract hdiameter) bot_le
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

/-- The concrete local-to-global sweep contraction leaves only the sharp
component diameter as input. -/
theorem determinantCorrected_normalized_rate_bound_of_component_diameter
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdiameter : ∀ U V : OrthogonalDetComponent (d + 1) 1,
      edist U V ≤ ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  exact determinantCorrected_normalized_rate_bound_of_component_facts
    d m (by omega) hm A x
    (correctedComponentParityCouplingKernel_contracts d hd) hdiameter

/-- Certificate-free sharp-rate upper bound for `C(X_m)` against conditional
Haar on `SO(d+1)`. -/
theorem determinantCorrected_normalized_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  apply determinantCorrected_normalized_rate_bound_of_component_diameter
    d m hd hm A x
  intro U V
  simpa [intrinsicDiameterBound] using
    (orthogonalDetComponent_edist_le_pi_sqrt_floor U V)

/-- Exponential form `π exp(-m/(d+1))` of the corrected normalized upper
bound. -/
theorem determinantCorrected_normalized_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  exact (determinantCorrected_normalized_rate_bound_unconditional
    d m hd hm A x).trans (by
      apply ENNReal.ofReal_le_ofReal
      exact diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega))

/-- Manuscript-facing corrected upper bound, combining the sharp contraction
rate with the universal determinant-one-Haar cap. -/
theorem determinantCorrected_normalized_upper_min_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) (determinantCorrectedProcessLaw d m (by omega) A x)
  · exact determinantCorrected_normalized_rate_bound_unconditional
      d m hd hm A x

/-- Exponential version of the corrected normalized upper minimum. -/
theorem determinantCorrected_normalized_upper_min_exp_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
      d (by omega) (determinantCorrectedProcessLaw d m (by omega) A x)
  · exact determinantCorrected_normalized_exponential_bound_unconditional
      d m hd hm A x

/-- Unnormalized Frobenius form of the sharp-rate corrected bound. -/
theorem determinantCorrected_frobenius_rate_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedProcessLaw d m (by omega) A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (determinantCorrected_normalized_rate_bound_unconditional
          d m hd hm A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc, sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

/-- Unnormalized Frobenius exponential form. -/
theorem determinantCorrected_frobenius_exponential_bound_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedProcessLaw d m (by omega) A x)
          (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (determinantCorrected_normalized_exponential_bound_unconditional
          d m hd hm A x) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- Proposition `prop:SO`, upper-bound clause: the four manuscript
inequalities with the corrected sampler and conditional `SO(d+1)` Haar. -/
theorem manuscript_determinantCorrected_wasserstein_upper_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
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
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨determinantCorrected_normalized_upper_min_unconditional
      d m hd hm A x, ?_,
    determinantCorrected_frobenius_rate_bound_unconditional d m hd hm A x,
    determinantCorrected_frobenius_exponential_bound_unconditional
      d m hd hm A x⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

/-! ## Explicit and strong lower-bound transfer -/

/-- Proposition `prop:SO`, explicit lower-bound clause, with exactly the
same finite-dimensional constant as for the uncorrected sampler. -/
theorem determinantCorrected_explicitLowerBound_succ_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℕ} (hp : 0 < p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ ((p : ℝ)⁻¹) ≤
      normalizedWasserstein p (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedProcessSupport_cover_one_div_four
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
      exact determinantCorrection_det d (by omega) U
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet (by norm_num) hRlt (by norm_num) (by norm_num)
  have hsep := normalizedFiniteNetSeparation (n := d + 1) (by omega)
    (source := determinantCorrectedProcessLaw d m (by omega) A x)
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_determinantCorrectedProcessSupport d m (by omega) A x)
    (determinantCorrectedProcessLaw_processSupport_eq_one
      d m (by omega) A x)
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
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
      rw [← normalized_quarter_scale_cancel (d + 1) (by omega)]
      exact hsep

/-- Proposition `prop:SO`, exact real-exponent lower-bound clause for every
`p ≥ 1`. -/
theorem determinantCorrected_explicitLowerBound_realExponent_succ_unconditional
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal (1 / 4 : ℝ) *
        ENNReal.ofReal (1 - separationError (d + 1) m) ^ p⁻¹ ≤
      normalizedWassersteinReal p (d + 1)
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedProcessSupport_cover_one_div_four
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
      exact determinantCorrection_det d (by omega) U
    rw [← haarSmallBallBound_oneHalf_threeFourths (d + 1)]
    exact specialOrthogonalHaarAmbient_normalizedBallEvent_le_haarSmallBallBound
      d (by omega) z hzdet (by norm_num) hRlt (by norm_num) (by norm_num)
  have hsep := normalizedFiniteNetSeparationReal (n := d + 1) (by omega)
    (source := determinantCorrectedProcessLaw d m (by omega) A x)
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_determinantCorrectedProcessSupport
      d m (by omega) A x)
    (determinantCorrectedProcessLaw_processSupport_eq_one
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
        (determinantCorrectedProcessLaw d m (by omega) A x)
        (specialOrthogonalHaarAmbient d (by omega)) := by
      norm_num at hsep ⊢
      exact hsep

/-- The fixed-radius witness used for the strong lower bound is eventually
below corrected normalized `W₁`, with the same error term as before. -/
theorem determinantCorrected_strongLowerWitness_le_wasserstein_one_eventually
    {m : ℕ → ℕ} (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1))
    {r : ℝ} (hr0 : 0 < r) (hr : r < Real.sqrt 2) :
    ∀ᶠ d : ℕ in atTop,
      strongLowerWitness m r d ≤
        normalizedWasserstein 1 (d + 1)
          (determinantCorrectedProcessLawAllDimensions d (m d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d) := by
  have hdpos : ∀ᶠ d : ℕ in atTop, 0 < d :=
    eventually_atTop.2 ⟨1, fun d hd ↦ by omega⟩
  filter_upwards [hdpos] with d hd
  rw [determinantCorrectedProcessLawAllDimensions_eq d (m d) (by omega),
    specialOrthogonalHaarAmbientAllDimensions_eq d (by omega)]
  let delta := strongLowerDelta r
  let R := strongLowerRadius r
  let a := strongLowerCap r
  obtain ⟨Z, hZcard, hZS, hnet⟩ :=
    exists_determinantCorrectedProcessSupport_cover d (by omega)
      (hmpos d) (strongLowerDelta_pos hr) (A d) (x d)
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
    (source := determinantCorrectedProcessLaw d (m d) (by omega) (A d) (x d))
    (target := specialOrthogonalHaarAmbient d (by omega)) Z
    (measurableSet_determinantCorrectedProcessSupport
      d (m d) (by omega) (A d) (x d))
    (determinantCorrectedProcessLaw_processSupport_eq_one
      d (m d) (by omega) (A d) (x d))
    (strongLowerDelta_pos hr).le
    (show delta < R by
      dsimp [delta, R]
      rw [strongLowerRadius, add_comm]
      linarith)
    hnet hball (p := 1) (by norm_num)
  have hsep' : ENNReal.ofReal r *
      (1 - min 1 ((Z.card : ℝ≥0∞) * B)) ≤
        normalizedWasserstein 1 (d + 1)
          (determinantCorrectedProcessLaw d (m d) (by omega) (A d) (x d))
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

/-- Proposition `prop:SO`, strong-lower `W₁` clause. -/
theorem determinantCorrected_strongLower_wasserstein_one_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (determinantCorrectedProcessLawAllDimensions d (m d) (A d) (x d))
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
      determinantCorrected_strongLowerWitness_le_wasserstein_one_eventually
        hmpos A x hr0 hr
    filter_upwards [hqlower, hsep] with d hd hle
    exact hd.trans_le hle
  · intro q hq
    have hupper : ∀ d : ℕ,
        normalizedWasserstein 1 (d + 1)
          (determinantCorrectedProcessLawAllDimensions d (m d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d) ≤
        ENNReal.ofReal (Real.sqrt 2) := by
      intro d
      by_cases hd : 1 ≤ d
      · rw [determinantCorrectedProcessLawAllDimensions_eq d (m d) hd,
          specialOrthogonalHaarAmbientAllDimensions_eq d hd]
        exact (normalizedWasserstein_one_le_two _ _).trans
          (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
            d hd _)
      · simp only [determinantCorrectedProcessLawAllDimensions,
          specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
        exact (normalizedWasserstein_one_le_two _ _).trans
          (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two (by omega) _)
    filter_upwards [] with d
    exact (hupper d).trans_lt hq

/-- Proposition `prop:SO`, strong-lower `W₂` clause. -/
theorem determinantCorrected_strongLower_wasserstein_two_tendsto
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 2 (d + 1)
        (determinantCorrectedProcessLawAllDimensions d (m d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
      (nhds (ENNReal.ofReal (Real.sqrt 2))) := by
  rw [tendsto_order]
  constructor
  · intro q hq
    have hW1 := determinantCorrected_strongLower_wasserstein_one_tendsto
      hdepth hmpos A x
    have hqW1 := hW1.eventually_const_lt hq
    filter_upwards [hqW1] with d hd
    exact hd.trans_le (normalizedWasserstein_one_le_two _ _)
  · intro q hq
    filter_upwards [] with d
    by_cases hd : 1 ≤ d
    · rw [determinantCorrectedProcessLawAllDimensions_eq d (m d) hd,
        specialOrthogonalHaarAmbientAllDimensions_eq d hd]
      exact (normalizedWasserstein_two_specialOrthogonalHaarAmbient_le_sqrt_two
        d hd _).trans_lt hq
    · simp only [determinantCorrectedProcessLawAllDimensions,
        specialOrthogonalHaarAmbientAllDimensions, dif_neg hd]
      exact (normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
        (by omega) _).trans_lt hq

/-- The two strong-lower limits packaged exactly as Proposition `prop:SO`. -/
theorem determinantCorrected_sublinearDepth_obstruction
    {m : ℕ → ℕ} (hdepth : SublinearLogDepth m) (hmpos : ∀ d, 0 < m d)
    (A : (d : ℕ) → Fin (m d + 1) → OrthogonalMatrix (d + 1))
    (x : (d : ℕ) → OrthogonalMatrix (d + 1)) :
    Tendsto (fun d : ℕ ↦
      normalizedWasserstein 1 (d + 1)
        (determinantCorrectedProcessLawAllDimensions d (m d) (A d) (x d))
        (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) ∧
      Tendsto (fun d : ℕ ↦
        normalizedWasserstein 2 (d + 1)
          (determinantCorrectedProcessLawAllDimensions d (m d) (A d) (x d))
          (specialOrthogonalHaarAmbientAllDimensions d)) atTop
        (nhds (ENNReal.ofReal (Real.sqrt 2))) :=
  ⟨determinantCorrected_strongLower_wasserstein_one_tendsto
      hdepth hmpos A x,
    determinantCorrected_strongLower_wasserstein_two_tendsto
      hdepth hmpos A x⟩

/-! ## Singularity in total variation -/

/-- Conditional determinant-one Haar is absolutely continuous with respect
to full orthogonal Haar.  This follows from the exact fair-component
decomposition and is useful for transporting Haar-null support envelopes. -/
theorem specialOrthogonalHaarAmbient_absolutelyContinuous
    (d : ℕ) (hd : 1 ≤ d) :
    (specialOrthogonalHaarAmbient d hd :
      Measure (OrthogonalMatrix (d + 1))) ≪
      (haarProbability (OrthogonalMatrix (d + 1)) :
        Measure (OrthogonalMatrix (d + 1))) := by
  intro s hs
  have hmix :
      (orthogonalHaarFromComponents d hd :
        Measure (OrthogonalMatrix (d + 1))) s = 0 := by
    rw [orthogonalHaarFromComponents_eq_haar]
    exact hs
  simp only [orthogonalHaarFromComponents, probabilityMixture_toMeasure,
    Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Fintype.univ_bool, Finset.sum_insert,
    Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_singleton, ParityCouplingKernel.fairWeight] at hmix
  have hzero : (↑(1 / 2 : ℝ≥0) : ℝ≥0∞) *
      (specialOrthogonalHaarAmbient d hd :
        Measure (OrthogonalMatrix (d + 1))) s = 0 := by
    apply le_antisymm
    · exact (le_add_of_nonneg_left bot_le).trans_eq hmix
    · exact bot_le
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- A compact measurable envelope containing the corrected sampler range.
It is the union of the original range and one fixed left-reflected copy. -/
def determinantCorrectionSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  samplerRange d m A x ∪
    (fun U ↦ componentParityReflection d hd true * U) ''
      samplerRange d m A x

theorem isCompact_determinantCorrectionSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact (determinantCorrectionSupportEnvelope d m hd A x) := by
  apply (isCompact_samplerRange d m A x).union
  exact (isCompact_samplerRange d m A x).image
    (continuous_const.mul continuous_id)

theorem measurableSet_determinantCorrectionSupportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet (determinantCorrectionSupportEnvelope d m hd A x) :=
  (isCompact_determinantCorrectionSupportEnvelope d m hd A x).isClosed.measurableSet

theorem determinantCorrection_mem_supportEnvelope
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x U : OrthogonalMatrix (d + 1))
    (hU : U ∈ samplerRange d m A x) :
    determinantCorrection d hd U ∈
      determinantCorrectionSupportEnvelope d m hd A x := by
  cases hparity : orthogonalMatrixParity U with
  | false =>
      left
      simpa [determinantCorrection, hparity] using hU
  | true =>
      right
      refine ⟨U, hU, ?_⟩
      simp [determinantCorrection, hparity]

/-- The corrected process assigns probability one to its compact support
envelope. -/
theorem determinantCorrectedProcessLaw_supportEnvelope_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (determinantCorrectedProcessLaw d m hd A x :
      Measure (OrthogonalMatrix (d + 1)))
        (determinantCorrectionSupportEnvelope d m hd A x) = 1 := by
  rw [determinantCorrectedProcessLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_determinantCorrection d hd)
      (measurableSet_determinantCorrectionSupportEnvelope d m hd A x)]
  apply le_antisymm
  · exact (measure_mono (subset_univ _)).trans_eq measure_univ
  · rw [← processLaw_samplerRange_eq_one d m A x]
    apply measure_mono
    intro U hU
    exact determinantCorrection_mem_supportEnvelope d m hd A x U hU

/-- Left translating a Haar-null set is Haar-null. -/
theorem orthogonalHaar_image_mul_left_eq_zero
    {n : ℕ} (G : OrthogonalMatrix n) (s : Set (OrthogonalMatrix n))
    (hs : (haarProbability (OrthogonalMatrix n) :
      Measure (OrthogonalMatrix n)) s = 0) :
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        ((fun U ↦ G * U) '' s) = 0 := by
  rw [show (fun U ↦ G * U) '' s =
      (fun U ↦ G⁻¹ * U) ⁻¹' s by
    ext U
    constructor
    · rintro ⟨V, hV, rfl⟩
      simpa using hV
    · intro hU
      refine ⟨G⁻¹ * U, hU, ?_⟩
      simp]
  rw [measure_preimage_mul]
  exact hs

/-- If the original sampler range is full-Haar-null, its determinant-
corrected support envelope is also full-Haar-null. -/
theorem orthogonalHaar_supportEnvelope_eq_zero_of_samplerRange
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hnull : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) (samplerRange d m A x) = 0) :
    (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1)))
        (determinantCorrectionSupportEnvelope d m hd A x) = 0 := by
  unfold determinantCorrectionSupportEnvelope
  rw [measure_union_null hnull]
  exact orthogonalHaar_image_mul_left_eq_zero
    (componentParityReflection d hd true) (samplerRange d m A x) hnull

/-- Dimension obstruction for the determinant-corrected sampler, stated
before simplifying the manuscript's integer threshold. -/
theorem determinantCorrectedProcessLaw_totalVariation_eq_one_of_dimension
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hdim : m * d < orthogonalGroupDimension (d + 1)) :
    totalVariationDistance (determinantCorrectedProcessLaw d m hd A x)
      (specialOrthogonalHaarAmbient d hd) = 1 := by
  let E := determinantCorrectionSupportEnvelope d m hd A x
  have hfull : (haarProbability (OrthogonalMatrix (d + 1)) :
      Measure (OrthogonalMatrix (d + 1))) E = 0 := by
    apply orthogonalHaar_supportEnvelope_eq_zero_of_samplerRange d m hd A x
    exact haarProbability_samplerRange_eq_zero_of_ac_hausdorff d m A x
      (haarProbability_absolutelyContinuous_orthogonalHausdorffMeasure_unconditional
        d (by omega)) hdim
  have htarget : (specialOrthogonalHaarAmbient d hd :
      Measure (OrthogonalMatrix (d + 1))) E = 0 :=
    (specialOrthogonalHaarAmbient_absolutelyContinuous d hd) hfull
  exact totalVariationDistance_eq_one_of_full_null _ _
    (measurableSet_determinantCorrectionSupportEnvelope d m hd A x)
    (determinantCorrectedProcessLaw_supportEnvelope_eq_one d m hd A x)
    htarget

/-- Proposition `prop:SO`, singularity clause: if `2m < d+1`, then
`C(X_m)` and conditional Haar on `SO(d+1)` have total variation one. -/
theorem determinantCorrectedProcessLaw_totalVariation_eq_one
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hm : 2 * m < d + 1) :
    totalVariationDistance (determinantCorrectedProcessLaw d m hd A x)
      (specialOrthogonalHaarAmbient d hd) = 1 := by
  apply determinantCorrectedProcessLaw_totalVariation_eq_one_of_dimension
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

end

end RotationMixing

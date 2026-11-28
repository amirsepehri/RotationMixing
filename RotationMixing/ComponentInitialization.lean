import RotationMixing.ComponentHaarDecomposition
import RotationMixing.MatchedRealization

/-!
# Initial determinant-matched component pair

An ambient orthogonal matrix is encoded in the determinant-one component by
right multiplication with the canonical parity reflection.  The comparison
law at time zero is Haar probability on the same determinant component.
-/

open Matrix MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace RotationMixing

noncomputable section

/-- Correct an arbitrary ambient orthogonal matrix into the determinant-one
component. -/
def encodeOrthogonalMatrix (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) :
    OrthogonalDetComponent (d + 1) 1 :=
  ⟨X * componentParityReflection d hd (orthogonalMatrixParity X), by
    change Matrix.det
      (X.1 * (componentParityReflection d hd
        (orthogonalMatrixParity X)).1) = 1
    rw [Matrix.det_mul, orthogonalMatrix_det_eq_componentParitySign,
      componentParityReflection_det]
    cases orthogonalMatrixParity X <;> norm_num [componentParitySign]⟩

@[simp]
theorem encodeOrthogonalMatrix_val (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) :
    (encodeOrthogonalMatrix d hd X).1 =
      X * componentParityReflection d hd (orthogonalMatrixParity X) := rfl

/-- Decoding an encoded ambient matrix in its original parity recovers it
exactly. -/
@[simp]
theorem decode_encodeOrthogonalMatrix (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) :
    componentParityDecodeRealization d hd (orthogonalMatrixParity X)
      (encodeOrthogonalMatrix d hd X) = X := by
  change (X * componentParityReflection d hd (orthogonalMatrixParity X)) *
      componentParityReflection d hd (orthogonalMatrixParity X) = X
  rw [mul_assoc, componentParityReflection_sq, mul_one]

/-- Unit mass at one Boolean determinant label. -/
def boolPointWeight (a : Bool) (sigma : Bool) : ℝ≥0 :=
  if sigma = a then 1 else 0

@[simp]
theorem boolPointWeight_sum (a : Bool) : ∑ sigma, boolPointWeight a sigma = 1 := by
  cases a <;> norm_num [boolPointWeight, Fintype.univ_bool]

/-- A finite mixture with Boolean point-mass weights is its selected
conditional law. -/
theorem probabilityMixture_boolPointWeight
    {α : Type*} [MeasurableSpace α]
    (a : Bool) (mu : Bool → ProbabilityMeasure α) :
    probabilityMixture (boolPointWeight a) (boolPointWeight_sum a) mu = mu a := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [probabilityMixture_toMeasure, Fintype.univ_bool,
    Finset.sum_insert, Finset.mem_singleton, Bool.true_eq_false,
    not_false_eq_true, Finset.sum_singleton]
  cases a <;> simp [boolPointWeight]

/-- At time zero, compare the encoded deterministic point with Haar on the
same determinant component.  Unused conditional branches are filled by the
same laws; their weight is zero. -/
def initialComponentPair (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) :
    MatchedComponentPair (OrthogonalDetComponent (d + 1) 1) where
  weight := boolPointWeight (orthogonalMatrixParity X)
  weight_sum := boolPointWeight_sum (orthogonalMatrixParity X)
  left _ := MeasureTheory.diracProba (encodeOrthogonalMatrix d hd X)
  right _ := haarProbability (OrthogonalDetComponent (d + 1) 1)

/-- The label-aware ambient realization of the initial left law is the
original deterministic point mass. -/
theorem initialComponentPair_realizedLeft (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) :
    (initialComponentPair d hd X).realizedLeft
        (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      MeasureTheory.diracProba X := by
  unfold MatchedComponentPair.realizedLeft initialComponentPair
  rw [probabilityMixture_boolPointWeight]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map
      (componentParityDecodeRealization d hd (orthogonalMatrixParity X))
      (Measure.dirac (encodeOrthogonalMatrix d hd X)) = Measure.dirac X
  rw [Measure.map_dirac'
    (measurable_componentParityDecodeRealization d hd
      (orthogonalMatrixParity X))]
  rw [decode_encodeOrthogonalMatrix]

/-- The label-aware realization of the initial right law is component Haar
in the same determinant component as the starting point. -/
theorem initialComponentPair_realizedRight (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) :
    (initialComponentPair d hd X).realizedRight
        (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      decodedComponentHaar d hd (orthogonalMatrixParity X) := by
  unfold MatchedComponentPair.realizedRight initialComponentPair
  exact probabilityMixture_boolPointWeight _ _

/-- The initial component transport is bounded by any uniform intrinsic
diameter bound for the determinant-one component. -/
theorem initialComponentPair_wasserstein_le (d : ℕ) (hd : 1 ≤ d)
    (X : OrthogonalMatrix (d + 1)) (D : ℝ≥0∞)
    (hD : ∀ U V : OrthogonalDetComponent (d + 1) 1, edist U V ≤ D) :
    (initialComponentPair d hd X).wasserstein ≤ D :=
  MatchedComponentPair.wasserstein_le_of_edist_le _ D hD

end

end RotationMixing

import RotationMixing.Haar
import RotationMixing.PlaneRotation
import RotationMixing.Triangular
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.Probability.UniformOn

/-!
# The sequential adjacent-rotation sampler

This file gives the concrete state space, random-parameter law, sweep map, and
multi-sweep output law from equations (1)--(2) of the manuscript.  Angles live
on `Real.Angle`, so their normalized Haar law is literally the uniform law
modulo `2π`; permutations carry the uniform counting probability.
-/

open MeasureTheory

namespace RotationMixing

noncomputable section

/-- The canonical quotient measurable structure on circle-valued angles. -/
noncomputable instance angleMeasurableSpace : MeasurableSpace Real.Angle :=
  QuotientAddGroup.measurableSpace (AddSubgroup.zmultiples (2 * Real.pi))

/-- On the angle quotient, the canonical measurable structure is Borel. -/
instance angleBorelSpace : BorelSpace Real.Angle := by
  change BorelSpace (AddCircle (2 * Real.pi))
  infer_instance

/-- Positivity of the circumference used by `Real.Angle`. -/
instance anglePeriodPositive : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Compactness of the angle circle, exposed through the non-reducible `Real.Angle` wrapper. -/
noncomputable instance angleCompactSpace : CompactSpace Real.Angle := by
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

/-- Permutations use the discrete measurable structure. -/
instance permutationMeasurableSpace (n : ℕ) :
    MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Permutations carry the discrete topology.  This makes the full sampler parameter space
compact and lets us record its output support as a compact, hence measurable, set. -/
instance permutationTopologicalSpace (n : ℕ) :
    TopologicalSpace (Equiv.Perm (Fin n)) := ⊥

instance permutationDiscreteTopology (n : ℕ) :
    DiscreteTopology (Equiv.Perm (Fin n)) :=
  discreteTopology_bot _

/-- The normalized uniform probability on one angle. -/
def uniformAngle : ProbabilityMeasure Real.Angle :=
  ⟨AddCircle.haarAddCircle,
    AddCircle.instIsProbabilityMeasureRealHaarAddCircle⟩

/-- The uniform counting probability on permutations of `Fin n`. -/
def uniformPermutation (n : ℕ) : ProbabilityMeasure (Equiv.Perm (Fin n)) :=
  ⟨ProbabilityTheory.uniformOn Set.univ, by infer_instance⟩

/-- An adjacent rotation acts in coordinates `i` and `i+1`. -/
def adjacentRotation {n : ℕ} (i : Fin n) (theta : Real.Angle) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  angleOrthogonal i.castSucc i.succ (ne_of_lt Fin.castSucc_lt_succ) theta

theorem continuous_adjacentRotation {n : ℕ} (i : Fin n) :
    Continuous (adjacentRotation i) :=
  continuous_angleOrthogonal i.castSucc i.succ (ne_of_lt Fin.castSucc_lt_succ)

@[simp]
theorem adjacentRotation_det {n : ℕ} (i : Fin n) (theta : Real.Angle) :
    Matrix.det (adjacentRotation i theta : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 :=
  angleCoordRot_det i.castSucc i.succ (ne_of_lt Fin.castSucc_lt_succ) theta

theorem measurable_adjacentRotation {n : ℕ} (i : Fin n) :
    Measurable (adjacentRotation i) :=
  (continuous_adjacentRotation i).measurable

/-- The ordered product `R_{n,n+1} ⋯ R_{1,2}`.  The parameter `n` is the
number of angles, so the matrices have order `n+1`. -/
def adjacentSweep (n : ℕ) (theta : Fin n → Real.Angle) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  (List.finRange n).foldl (fun Q i ↦ adjacentRotation i (theta i) * Q) 1

@[simp]
theorem adjacentSweep_zero (theta : Fin 0 → Real.Angle) :
    adjacentSweep 0 theta = 1 := rfl

/-- Every ordered sweep is orientation preserving. -/
@[simp]
theorem adjacentSweep_det (n : ℕ) (theta : Fin n → Real.Angle) :
    Matrix.det (adjacentSweep n theta : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
  unfold adjacentSweep
  have aux : ∀ (l : List (Fin n))
      (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Matrix.det (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 →
      Matrix.det
        ((l.foldl (fun Q i ↦ adjacentRotation i (theta i) * Q) Q :
          Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
    intro l
    induction l with
    | nil =>
        intro Q hQ
        simpa using hQ
    | cons i l ih =>
        intro Q hQ
        simp only [List.foldl_cons]
        apply ih
        simp [Matrix.det_mul, hQ]
  exact aux (List.finRange n) 1 (by simp)

/-- The sweep depends continuously on all of its angles. -/
theorem continuous_adjacentSweep (n : ℕ) : Continuous (adjacentSweep n) := by
  unfold adjacentSweep
  generalize hL : List.finRange n = L
  have aux : ∀ (l : List (Fin n))
      (f : (Fin n → Real.Angle) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Continuous f →
      Continuous (fun theta ↦
        l.foldl (fun Q i ↦ adjacentRotation i (theta i) * Q) (f theta)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons i l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact ((continuous_adjacentRotation i).comp (continuous_apply i)).mul hf
  exact aux L (fun _ ↦ 1) continuous_const

/-- The sweep map is Borel measurable for the finite-product measurable
structure, independently of the continuity-to-measurability instance for that
product. -/
theorem measurable_adjacentSweep (n : ℕ) : Measurable (adjacentSweep n) := by
  unfold adjacentSweep
  generalize hL : List.finRange n = L
  have aux : ∀ (l : List (Fin n))
      (f : (Fin n → Real.Angle) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Measurable f →
      Measurable (fun theta ↦
        l.foldl (fun Q i ↦ adjacentRotation i (theta i) * Q) (f theta)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons i l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact ((measurable_adjacentRotation i).comp (measurable_pi_apply i)).mul hf
  exact aux L (fun _ ↦ 1) measurable_const

/-- A permutation matrix, bundled as an orthogonal matrix. -/
def permutationOrthogonal (n : ℕ) (sigma : Equiv.Perm (Fin n)) :
    Matrix.orthogonalGroup (Fin n) ℝ := by
  refine ⟨sigma.permMatrix ℝ, ?_⟩
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix]
  rw [← Matrix.permMatrix_mul]
  simp

theorem measurable_permutationOrthogonal (n : ℕ) :
    Measurable (permutationOrthogonal n) :=
  Measurable.of_discrete

theorem continuous_permutationOrthogonal (n : ℕ) :
    Continuous (permutationOrthogonal n) :=
  continuous_of_discreteTopology

@[simp]
theorem permutationOrthogonal_det (n : ℕ) (sigma : Equiv.Perm (Fin n)) :
    Matrix.det (permutationOrthogonal n sigma : Matrix (Fin n) (Fin n) ℝ) =
      Equiv.Perm.sign sigma := by
  simp [permutationOrthogonal]

/-- Independent angles and a permutation form the randomness in one sweep. -/
abbrev SweepRandomness (n : ℕ) :=
  (Fin n → Real.Angle) × Equiv.Perm (Fin (n + 1))

/-- The product-uniform parameter law for one sweep. -/
def sweepParameterLaw (n : ℕ) : ProbabilityMeasure (SweepRandomness n) :=
  (ProbabilityMeasure.pi fun _ : Fin n ↦ uniformAngle).prod
    (uniformPermutation (n + 1))

/-- One random sweep `Q(theta) P`, as a deterministic function of its random
parameters. -/
def sweepFactor (n : ℕ) (omega : SweepRandomness n) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  adjacentSweep n omega.1 * permutationOrthogonal (n + 1) omega.2

/-- A sweep's determinant is exactly the sign of its permutation. -/
@[simp]
theorem sweepFactor_det (n : ℕ) (omega : SweepRandomness n) :
    Matrix.det (sweepFactor n omega : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      Equiv.Perm.sign omega.2 := by
  simp [sweepFactor, Matrix.det_mul]

theorem measurable_sweepFactor (n : ℕ) : Measurable (sweepFactor n) := by
  exact (measurable_adjacentSweep n).comp measurable_fst |>.mul
    ((measurable_permutationOrthogonal (n + 1)).comp measurable_snd)

theorem continuous_sweepFactor (n : ℕ) : Continuous (sweepFactor n) := by
  exact (continuous_adjacentSweep n).comp continuous_fst |>.mul
    ((continuous_permutationOrthogonal (n + 1)).comp continuous_snd)

/-- The probability law of one random sweep. -/
def sweepLaw (n : ℕ) : ProbabilityMeasure
    (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
  (sweepParameterLaw n).map (measurable_sweepFactor n).aemeasurable

/-- Independent randomness for `m` successive sweeps. -/
abbrev ProcessRandomness (n m : ℕ) := Fin m → SweepRandomness n

/-- The product law of all randomness used by `m` sweeps. -/
def processParameterLaw (n m : ℕ) : ProbabilityMeasure (ProcessRandomness n m) :=
  ProbabilityMeasure.pi fun _ : Fin m ↦ sweepParameterLaw n

/-- Equation (2) of the manuscript, with a deterministic orthogonal insertion
before the initial state and before every subsequent sweep. -/
def processOutput (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (omega : ProcessRandomness n m) :
    Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  (List.finRange m).foldl
    (fun X t ↦ A t.succ * sweepFactor n (omega t) * X) (A 0 * x)

@[simp]
theorem processOutput_zero (n : ℕ)
    (A : Fin 1 → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (omega : ProcessRandomness n 0) :
    processOutput n 0 A x omega = A 0 * x := rfl

/-- The multi-sweep output is measurable in all of its random parameters. -/
theorem measurable_processOutput (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Measurable (processOutput n m A x) := by
  unfold processOutput
  generalize hL : List.finRange m = L
  have aux : ∀ (l : List (Fin m))
      (f : ProcessRandomness n m → Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Measurable f →
      Measurable (fun omega ↦
        l.foldl (fun X t ↦ A t.succ * sweepFactor n (omega t) * X) (f omega)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons t l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact (measurable_const.mul
          ((measurable_sweepFactor n).comp (measurable_pi_apply t))).mul hf
  exact aux L (fun _ ↦ A 0 * x) measurable_const

/-- The multi-sweep output is continuous in its compact parameter space. -/
theorem continuous_processOutput (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    Continuous (processOutput n m A x) := by
  unfold processOutput
  generalize hL : List.finRange m = L
  have aux : ∀ (l : List (Fin m))
      (f : ProcessRandomness n m → Matrix.orthogonalGroup (Fin (n + 1)) ℝ),
      Continuous f →
      Continuous (fun omega ↦
        l.foldl (fun X t ↦ A t.succ * sweepFactor n (omega t) * X) (f omega)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons t l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact (continuous_const.mul
          ((continuous_sweepFactor n).comp (continuous_apply t))).mul hf
  exact aux L (fun _ ↦ A 0 * x) continuous_const

/-- The law `ν_{n,m}^{A,x}` from the manuscript (with matrix order `n+1`). -/
def processLaw (n m : ℕ)
    (A : Fin (m + 1) → Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    ProbabilityMeasure (Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :=
  (processParameterLaw n m).map (measurable_processOutput n m A x).aemeasurable

end

end RotationMixing

import RotationMixing.SharpSweepLipschitz

/-!
# Ordered rooted-tree sweeps

This module formalizes the ordered rooted trees and their coordinate-plane
rotation sweeps from the manuscript's second extension.  Vertex `0` is the
root; the rotation indexed by `k : Fin d` introduces the fresh vertex
`k + 1`, and its parent is required to have smaller index.

The main geometric facts proved here are independent of the choice of tree:
every factor has determinant one, the sweep is continuous and measurable,
prefixes preserve all not-yet-introduced coordinates, and the
right-trivialized infinitesimal generators form an orthonormal
Hilbert--Schmidt frame.  These are precisely the algebraic and differential
inputs used by the path-sweep proof.
-/

open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- An ordered rooted tree on vertices `Fin (d + 1)`.  The edge indexed by
`k : Fin d` joins its parent to the newly introduced vertex `k + 1`. -/
structure OrderedRootedTree (d : ℕ) where
  parent : Fin d → Fin (d + 1)
  parent_lt_child : ∀ k, (parent k).val < k.val + 1

/-- The fresh child vertex introduced at step `k`. -/
def orderedTreeChild {d : ℕ} (k : Fin d) : Fin (d + 1) := k.succ

@[simp]
theorem orderedTreeChild_val {d : ℕ} (k : Fin d) :
    (orderedTreeChild k).val = k.val + 1 := rfl

theorem OrderedRootedTree.parent_ne_child {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    T.parent k ≠ orderedTreeChild k :=
  ne_of_lt (T.parent_lt_child k)

theorem orderedTreeChild_injective {d : ℕ} :
    Function.Injective (@orderedTreeChild d) := by
  intro k l h
  apply Fin.ext
  simpa using congrArg Fin.val h

/-- The coordinate-plane rotation attached to one ordered-tree edge. -/
def orderedTreeRotation {d : ℕ} (T : OrderedRootedTree d) (k : Fin d)
    (theta : Real.Angle) : OrthogonalMatrix (d + 1) :=
  angleOrthogonal (T.parent k) (orderedTreeChild k)
    (T.parent_ne_child k) theta

theorem continuous_orderedTreeRotation {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    Continuous (orderedTreeRotation T k) :=
  continuous_angleOrthogonal (T.parent k) (orderedTreeChild k)
    (T.parent_ne_child k)

theorem measurable_orderedTreeRotation {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    Measurable (orderedTreeRotation T k) :=
  (continuous_orderedTreeRotation T k).measurable

@[simp]
theorem orderedTreeRotation_det {d : ℕ} (T : OrderedRootedTree d)
    (k : Fin d) (theta : Real.Angle) :
    Matrix.det (orderedTreeRotation T k theta).1 = 1 :=
  angleCoordRot_det _ _ (T.parent_ne_child k) theta

/-- The ordered product of tree-edge rotations. -/
def orderedTreeSweep (d : ℕ) (T : OrderedRootedTree d)
    (theta : Fin d → Real.Angle) : OrthogonalMatrix (d + 1) :=
  (List.finRange d).foldl
    (fun Q k ↦ orderedTreeRotation T k (theta k) * Q) 1

@[simp]
theorem orderedTreeSweep_zero (T : OrderedRootedTree 0)
    (theta : Fin 0 → Real.Angle) : orderedTreeSweep 0 T theta = 1 := rfl

/-- Every ordered-tree sweep is orientation preserving. -/
@[simp]
theorem orderedTreeSweep_det (d : ℕ) (T : OrderedRootedTree d)
    (theta : Fin d → Real.Angle) :
    Matrix.det (orderedTreeSweep d T theta).1 = 1 := by
  unfold orderedTreeSweep
  have aux : ∀ (l : List (Fin d)) (Q : OrthogonalMatrix (d + 1)),
      Matrix.det Q.1 = 1 →
      Matrix.det
        (l.foldl (fun Z k ↦ orderedTreeRotation T k (theta k) * Z) Q).1 = 1 := by
    intro l
    induction l with
    | nil =>
        intro Q hQ
        simpa using hQ
    | cons k l ih =>
        intro Q hQ
        simp only [List.foldl_cons]
        apply ih
        change Matrix.det
          ((orderedTreeRotation T k (theta k)).1 * Q.1) = 1
        rw [Matrix.det_mul, orderedTreeRotation_det, hQ, one_mul]
  exact aux (List.finRange d) 1 (by simp)

/-- Ordered-tree sweeps depend continuously on all angle coordinates. -/
theorem continuous_orderedTreeSweep (d : ℕ) (T : OrderedRootedTree d) :
    Continuous (orderedTreeSweep d T) := by
  unfold orderedTreeSweep
  generalize hL : List.finRange d = L
  have aux : ∀ (l : List (Fin d))
      (f : (Fin d → Real.Angle) → OrthogonalMatrix (d + 1)),
      Continuous f →
      Continuous (fun theta ↦
        l.foldl (fun Q k ↦ orderedTreeRotation T k (theta k) * Q)
          (f theta)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons k l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact ((continuous_orderedTreeRotation T k).comp
          (continuous_apply k)).mul hf
  exact aux L (fun _ ↦ 1) continuous_const

theorem measurable_orderedTreeSweep (d : ℕ) (T : OrderedRootedTree d) :
    Measurable (orderedTreeSweep d T) :=
  (continuous_orderedTreeSweep d T).measurable

/-- A prefix consisting of the first `k` rotations, using real angle lifts. -/
def orderedTreeRealPrefix {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) (k : ℕ) : OrthogonalMatrix (d + 1) :=
  ((List.finRange d).take k).foldl
    (fun Q i ↦ orderedTreeRotation T i (x i : Real.Angle) * Q) 1

@[simp]
theorem orderedTreeRealPrefix_zero {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) : orderedTreeRealPrefix T x 0 = 1 := by
  simp [orderedTreeRealPrefix]

theorem orderedTreeRealPrefix_succ {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) (k : ℕ) (hk : k < d) :
    orderedTreeRealPrefix T x (k + 1) =
      orderedTreeRotation T ⟨k, hk⟩ (x ⟨k, hk⟩ : Real.Angle) *
        orderedTreeRealPrefix T x k := by
  rw [orderedTreeRealPrefix,
    ← List.take_append_getElem (l := List.finRange d) (i := k) (by simpa)]
  simp [List.foldl_append, orderedTreeRealPrefix]

theorem orderedTreeRealPrefix_full {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) :
    orderedTreeRealPrefix T x d =
      orderedTreeSweep d T (fun i ↦ (x i : Real.Angle)) := by
  have htake : (List.finRange d).take d = List.finRange d := by simp
  simp only [orderedTreeRealPrefix, orderedTreeSweep, htake]

/-- A fold of tree rotations fixes a coordinate which occurs in none of its
edges. -/
theorem foldl_orderedTreeRotation_mulVec_stdBasis {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ)
    (j : Fin (d + 1)) (l : List (Fin d))
    (hl : ∀ i ∈ l, j ≠ T.parent i ∧ j ≠ orderedTreeChild i)
    (Q : OrthogonalMatrix (d + 1)) (hQ : Q.1 *ᵥ stdBasis j = stdBasis j) :
    (l.foldl
      (fun Z i ↦ orderedTreeRotation T i (x i : Real.Angle) * Z) Q).1 *ᵥ
        stdBasis j = stdBasis j := by
  induction l generalizing Q with
  | nil => simpa using hQ
  | cons i l ih =>
      rw [List.foldl_cons]
      apply ih
      · intro r hr
        exact hl r (List.mem_cons_of_mem i hr)
      · change
          (angleCoordRot (T.parent i) (orderedTreeChild i)
            (x i : Real.Angle) * Q.1) *ᵥ stdBasis j = stdBasis j
        rw [← Matrix.mulVec_mulVec, hQ]
        exact angleCoordRot_mulVec_stdBasis_of_ne
          (T.parent i) (orderedTreeChild i) j
          (hl i (by simp)).1 (hl i (by simp)).2 _

/-- A prefix through steps `< k` fixes every coordinate with index strictly
larger than `k`. -/
theorem orderedTreeRealPrefix_mulVec_stdBasis_of_lt {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ)
    (k : ℕ) (j : Fin (d + 1)) (hkj : k < j.val) :
    (orderedTreeRealPrefix T x k).1 *ᵥ stdBasis j = stdBasis j := by
  apply foldl_orderedTreeRotation_mulVec_stdBasis T x j
    ((List.finRange d).take k)
  · intro i hi
    have hik : i.val < k := by
      rw [List.mem_take_iff_idxOf_lt (List.mem_finRange i)] at hi
      simpa using hi
    constructor <;> apply Fin.ne_of_val_ne
    · have hp : (T.parent i).val < i.val + 1 := T.parent_lt_child i
      omega
    · simp only [orderedTreeChild_val]
      omega
  · simp

theorem orderedTreeRealPrefix_transpose_mulVec_stdBasis_of_lt {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ)
    (k : ℕ) (j : Fin (d + 1)) (hkj : k < j.val) :
    (orderedTreeRealPrefix T x k).1.transpose *ᵥ stdBasis j = stdBasis j := by
  let Q := orderedTreeRealPrefix T x k
  have hfix : Q.1 *ᵥ stdBasis j = stdBasis j :=
    orderedTreeRealPrefix_mulVec_stdBasis_of_lt T x k j hkj
  calc
    Q.1.transpose *ᵥ stdBasis j =
        Q.1.transpose *ᵥ (Q.1 *ᵥ stdBasis j) :=
      congrArg (fun u ↦ Q.1.transpose *ᵥ u) hfix.symm
    _ = (Q.1.transpose * Q.1) *ᵥ stdBasis j :=
      Matrix.mulVec_mulVec _ _ _
    _ = stdBasis j := by
      rw [(Matrix.mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mp Q.2]
      simp

/-- The prefix-transported parent vector at tree edge `k`. -/
def orderedTreeFrameVector {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) (k : Fin d) : Fin (d + 1) → ℝ :=
  (orderedTreeRealPrefix T x k.val).1.transpose *ᵥ stdBasis (T.parent k)

/-- The corresponding right-trivialized infinitesimal generator. -/
def orderedTreeFrame {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) (k : Fin d) : Mat (d + 1) :=
  nestedWedge orderedTreeChild (orderedTreeFrameVector T x) k

theorem orderedTreeFrameVector_norm {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) (k : Fin d) :
    orderedTreeFrameVector T x k ⬝ᵥ orderedTreeFrameVector T x k = 1 := by
  let Q := orderedTreeRealPrefix T x k.val
  change (Q.1.transpose *ᵥ stdBasis (T.parent k)) ⬝ᵥ
      (Q.1.transpose *ᵥ stdBasis (T.parent k)) = 1
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff (Fin (d + 1)) ℝ).mp Q.2]
  simp

theorem orderedTreeFrameVector_later_child_zero {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ) (k l : Fin d)
    (hkl : k < l) :
    orderedTreeFrameVector T x k (orderedTreeChild l) = 0 := by
  let Q := orderedTreeRealPrefix T x k.val
  have hfix : Q.1 *ᵥ stdBasis (orderedTreeChild l) =
      stdBasis (orderedTreeChild l) :=
    orderedTreeRealPrefix_mulVec_stdBasis_of_lt T x k.val
      (orderedTreeChild l) (by
        simp only [orderedTreeChild_val]
        omega)
  have hentry := congrFun hfix (T.parent k)
  have hne : T.parent k ≠ orderedTreeChild l := by
    apply Fin.ne_of_val_ne
    have hp := T.parent_lt_child k
    simp only [orderedTreeChild_val]
    omega
  simpa [orderedTreeFrameVector, Q, Matrix.mulVec, stdBasis, hne] using hentry

theorem orderedTreeFrameVector_child_zero {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ) (k : Fin d) :
    orderedTreeFrameVector T x k (orderedTreeChild k) = 0 := by
  let Q := orderedTreeRealPrefix T x k.val
  have hfix : Q.1 *ᵥ stdBasis (orderedTreeChild k) =
      stdBasis (orderedTreeChild k) :=
    orderedTreeRealPrefix_mulVec_stdBasis_of_lt T x k.val
      (orderedTreeChild k) (by simp [orderedTreeChild])
  have hentry := congrFun hfix (T.parent k)
  have hne := T.parent_ne_child k
  simpa [orderedTreeFrameVector, Q, Matrix.mulVec, stdBasis, hne] using hentry

/-- Ordered-tree sweep generators form an orthonormal frame, independently
of the parent choices. -/
theorem hsInner_orderedTreeFrame {d : ℕ} (T : OrderedRootedTree d)
    (x : Fin d → ℝ) (k l : Fin d) :
    hsInner (orderedTreeFrame T x k) (orderedTreeFrame T x l) =
      if k = l then 1 else 0 := by
  exact hsInner_nestedWedge orderedTreeChild orderedTreeChild_injective
    (orderedTreeFrameVector T x)
    (orderedTreeFrameVector_norm T x)
    (orderedTreeFrameVector_child_zero T x)
    (orderedTreeFrameVector_later_child_zero T x) k l

/-- Parseval identity, hence the exact flat differential norm, for every
ordered rooted-tree frame. -/
theorem hsNormSq_orderedTreeFrame_sum {d : ℕ} (T : OrderedRootedTree d)
    (x c : Fin d → ℝ) :
    hsNormSq (∑ k, c k • orderedTreeFrame T x k) =
      ∑ k, (c k) ^ 2 := by
  exact hsNormSq_nestedWedge_sum orderedTreeChild orderedTreeChild_injective
    (orderedTreeFrameVector T x)
    (orderedTreeFrameVector_norm T x)
    (orderedTreeFrameVector_child_zero T x)
    (orderedTreeFrameVector_later_child_zero T x) c

/-- The coordinate generator transported through its ordered-tree prefix has
the frame representation used in the manuscript. -/
theorem conjugatedGenerator_orderedTreeRealPrefix {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ) (k : Fin d) :
    conjugatedGenerator (orderedTreeRealPrefix T x k.val).1
        (T.parent k) (orderedTreeChild k) =
      orderedTreeFrame T x k := by
  rw [conjugatedGenerator_eq_nestedWedge]
  · rfl
  · exact orderedTreeRealPrefix_transpose_mulVec_stdBasis_of_lt
      T x k.val (orderedTreeChild k) (by simp [orderedTreeChild])

/-- Right-trivialized velocity accumulated by the first `k` tree rotations. -/
def orderedTreeTangentPrefix {d : ℕ} (T : OrderedRootedTree d)
    (x v : Fin d → ℝ) : ℕ → Mat (d + 1)
  | 0 => 0
  | k + 1 => if hk : k < d then
      orderedTreeTangentPrefix T x v k +
        v ⟨k, hk⟩ • orderedTreeFrame T x ⟨k, hk⟩
    else orderedTreeTangentPrefix T x v k

@[simp]
theorem orderedTreeTangentPrefix_zero {d : ℕ} (T : OrderedRootedTree d)
    (x v : Fin d → ℝ) : orderedTreeTangentPrefix T x v 0 = 0 := rfl

theorem orderedTreeTangentPrefix_succ {d : ℕ} (T : OrderedRootedTree d)
    (x v : Fin d → ℝ) (k : ℕ) (hk : k < d) :
    orderedTreeTangentPrefix T x v (k + 1) =
      orderedTreeTangentPrefix T x v k +
        v ⟨k, hk⟩ • orderedTreeFrame T x ⟨k, hk⟩ := by
  simp [orderedTreeTangentPrefix, hk]

theorem matrixHasDerivAt_orderedTreeRotation_line {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d)
    (x v : Fin d → ℝ) (t : ℝ) :
    MatrixHasDerivAt
      (fun s ↦
        (orderedTreeRotation T k (sweepLine x v s k : Real.Angle)).1)
      (v k •
        ((orderedTreeRotation T k (sweepLine x v t k : Real.Angle)).1 *
          E (T.parent k) (orderedTreeChild k))) t := by
  intro a b
  have hrot := matrixHasDerivAt_angleCoordRot_coe
    (T.parent k) (orderedTreeChild k) (T.parent_ne_child k)
    (sweepLine x v t k) a b
  have hline : HasDerivAt (fun s : ℝ ↦ sweepLine x v s k) (v k) t := by
    simpa [sweepLine, mul_comm] using
      ((hasDerivAt_id t).mul_const (v k)).const_add (x k)
  have hrot' := hrot.1.hasDerivAt.congr_deriv hrot.2
  change DifferentiableAt ℝ
      (fun s : ℝ ↦ angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v s k : Real.Angle) a b) t ∧
    deriv (fun s : ℝ ↦ angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v s k : Real.Angle) a b) t =
      (v k • (angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v t k : Real.Angle) *
          E (T.parent k) (orderedTreeChild k))) a b
  have hraw : HasDerivAt
      (fun s : ℝ ↦ angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v s k : Real.Angle) a b)
      ((angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v t k : Real.Angle) *
          E (T.parent k) (orderedTreeChild k)) a b * v k) t := by
    simpa only [Function.comp_def] using hrot'.comp t hline
  have h : HasDerivAt
      (fun s : ℝ ↦ angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v s k : Real.Angle) a b)
      ((v k • (angleCoordRot (T.parent k) (orderedTreeChild k)
        (sweepLine x v t k : Real.Angle) *
          E (T.parent k) (orderedTreeChild k))) a b) t :=
    hraw.congr_deriv (by simp [Matrix.smul_apply, mul_comm])
  exact ⟨h.differentiableAt, h.deriv⟩

/-- Exact differentiation of every ordered-tree prefix along a straight line
in angle space. -/
theorem matrixHasDerivAt_orderedTreeRealPrefix_line {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    (t : ℝ) (k : ℕ) (hk : k ≤ d) :
    MatrixHasDerivAt
      (fun s ↦ (orderedTreeRealPrefix T (sweepLine x v s) k).1)
      ((orderedTreeRealPrefix T (sweepLine x v t) k).1 *
        orderedTreeTangentPrefix T (sweepLine x v t) v k) t := by
  induction k with
  | zero =>
      simpa using MatrixHasDerivAt.const (1 : Mat (d + 1)) t
  | succ k ih =>
      have hkd : k < d := by omega
      have ih' := ih (by omega : k ≤ d)
      have hrot := matrixHasDerivAt_orderedTreeRotation_line
        T ⟨k, hkd⟩ x v t
      have hmul := hrot.mul ih'
      simp only [orderedTreeRealPrefix_succ T _ k hkd,
        orderedTreeTangentPrefix_succ T _ v k hkd] at hmul ⊢
      rw [← conjugatedGenerator_orderedTreeRealPrefix
        T (sweepLine x v t) ⟨k, hkd⟩]
      have horth := (Matrix.mem_orthogonalGroup_iff (Fin (d + 1)) ℝ).mp
        (orderedTreeRealPrefix T (sweepLine x v t) k).2
      let R : Mat (d + 1) :=
        (orderedTreeRotation T ⟨k, hkd⟩
          (sweepLine x v t ⟨k, hkd⟩ : Real.Angle)).1
      let Q : Mat (d + 1) :=
        (orderedTreeRealPrefix T (sweepLine x v t) k).1
      let G : Mat (d + 1) :=
        E (T.parent ⟨k, hkd⟩) (orderedTreeChild ⟨k, hkd⟩)
      let S : Mat (d + 1) :=
        orderedTreeTangentPrefix T (sweepLine x v t) v k
      let c : ℝ := v ⟨k, hkd⟩
      have hQQ : Q * Q.transpose = 1 := by simpa [Q] using horth
      have htransport :
          (R * Q) * (Q.transpose * G * Q) = (R * G) * Q := by
        calc
          (R * Q) * (Q.transpose * G * Q) =
              (R * (Q * Q.transpose)) * G * Q := by
            noncomm_ring
          _ = (R * G) * Q := by rw [hQQ]; simp
      have hmatrix :
          (v ⟨k, hkd⟩ •
                ((orderedTreeRotation T ⟨k, hkd⟩
                    (sweepLine x v t ⟨k, hkd⟩ : Real.Angle)).1 *
                  E (T.parent ⟨k, hkd⟩)
                    (orderedTreeChild ⟨k, hkd⟩))) *
                (orderedTreeRealPrefix T (sweepLine x v t) k).1 +
              (orderedTreeRotation T ⟨k, hkd⟩
                    (sweepLine x v t ⟨k, hkd⟩ : Real.Angle)).1 *
                ((orderedTreeRealPrefix T (sweepLine x v t) k).1 *
                  orderedTreeTangentPrefix T (sweepLine x v t) v k) =
            ((orderedTreeRotation T ⟨k, hkd⟩
                    (sweepLine x v t ⟨k, hkd⟩ : Real.Angle)).1 *
                (orderedTreeRealPrefix T (sweepLine x v t) k).1) *
              (orderedTreeTangentPrefix T (sweepLine x v t) v k +
                v ⟨k, hkd⟩ •
                  conjugatedGenerator
                    (orderedTreeRealPrefix T (sweepLine x v t) k).1
                    (T.parent ⟨k, hkd⟩)
                    (orderedTreeChild ⟨k, hkd⟩)) := by
        change (c • (R * G)) * Q + R * (Q * S) =
          (R * Q) * (S + c • (Q.transpose * G * Q))
        calc
          (c • (R * G)) * Q + R * (Q * S) =
              c • ((R * G) * Q) + (R * Q) * S := by
            rw [smul_mul_assoc, Matrix.mul_assoc R Q S]
          _ = (R * Q) * S + c • ((R * G) * Q) := add_comm _ _
          _ = (R * Q) * (S + c • (Q.transpose * G * Q)) := by
            rw [Matrix.mul_add, mul_smul_comm, htransport]
      intro a b
      rcases hmul a b with ⟨hdiff, hderiv⟩
      constructor
      · exact hdiff
      · exact hderiv.trans
          (congrArg (fun M : Mat (d + 1) ↦ M a b) hmatrix)

theorem hsInner_orderedTreeTangentPrefix_frame {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    (r : ℕ) (l : Fin d) (hrl : r ≤ l.val) :
    hsInner (orderedTreeTangentPrefix T x v r)
      (orderedTreeFrame T x l) = 0 := by
  induction r with
  | zero => simp [orderedTreeTangentPrefix, hsInner]
  | succ r ih =>
      have hrd : r < d := by omega
      have hrl' : r ≤ l.val := by omega
      have hval : (⟨r, hrd⟩ : Fin d).val ≠ l.val := by
        change r ≠ l.val
        omega
      have hne : (⟨r, hrd⟩ : Fin d) ≠ l := Fin.ne_of_val_ne hval
      rw [orderedTreeTangentPrefix_succ T x v r hrd, hsInner_add_left,
        hsInner_smul_left, ih hrl', hsInner_orderedTreeFrame]
      simp [hne]

theorem hsNormSq_orderedTreeTangentPrefix_succ {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    (k : ℕ) (hk : k < d) :
    hsNormSq (orderedTreeTangentPrefix T x v (k + 1)) =
      hsNormSq (orderedTreeTangentPrefix T x v k) +
        v ⟨k, hk⟩ ^ 2 := by
  let S := orderedTreeTangentPrefix T x v k
  let F := orderedTreeFrame T x (⟨k, hk⟩ : Fin d)
  let c := v (⟨k, hk⟩ : Fin d)
  have hSF : hsInner S F = 0 :=
    hsInner_orderedTreeTangentPrefix_frame T x v k ⟨k, hk⟩ le_rfl
  have hFS : hsInner F S = 0 := by rw [hsInner_comm, hSF]
  have hFF : hsInner F F = 1 := by
    dsimp [F]
    rw [hsInner_orderedTreeFrame]
    simp
  rw [orderedTreeTangentPrefix_succ T x v k hk]
  change hsNormSq (S + c • F) = hsNormSq S + c ^ 2
  simp only [hsNormSq, hsInner_add_left, hsInner_add_right,
    hsInner_smul_left, hsInner_smul_right, hSF, hFS, hFF]
  ring

/-- The sharp sup-norm speed bound is uniform over all ordered trees. -/
theorem hsNormSq_orderedTreeTangentPrefix_le {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |v i| ≤ a)
    (k : ℕ) (hk : k ≤ d) :
    hsNormSq (orderedTreeTangentPrefix T x v k) ≤ (k : ℝ) * a ^ 2 := by
  induction k with
  | zero => simp [orderedTreeTangentPrefix, hsNormSq, hsInner]
  | succ k ih =>
      have hkd : k < d := by omega
      rw [hsNormSq_orderedTreeTangentPrefix_succ T x v k hkd]
      have hprev := ih (by omega : k ≤ d)
      have hsq : v (⟨k, hkd⟩ : Fin d) ^ 2 ≤ a ^ 2 := by
        nlinarith [hv (⟨k, hkd⟩ : Fin d),
          abs_nonneg (v (⟨k, hkd⟩ : Fin d)),
          sq_abs (v (⟨k, hkd⟩ : Fin d))]
      norm_num [Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Frobenius norm of the derivative of an ordered-tree sweep. -/
theorem frobenius_norm_orderedTreeSweepDerivative_le {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |v i| ≤ a) :
    ‖(orderedTreeRealPrefix T x d).1 *
        orderedTreeTangentPrefix T x v d‖ ≤
      Real.sqrt (2 * (d + 1 : ℝ)) * a := by
  rw [frobenius_norm_mul_left_orthogonal]
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) ha)).mp
  rw [frobenius_norm_sq, frobeniusSq_eq_two_mul_hsNormSq, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (d + 1 : ℝ))]
  have hT := hsNormSq_orderedTreeTangentPrefix_le
    T x v ha hv d le_rfl
  nlinarith [sq_nonneg a]

/-- Matrix path obtained by varying all tree-sweep angles simultaneously. -/
def orderedTreeSweepMatrixLine {d : ℕ} (T : OrderedRootedTree d)
    (x v : Fin d → ℝ) (t : ℝ) : Mat (d + 1) :=
  (orderedTreeRealPrefix T (sweepLine x v t) d).1

def orderedTreeSweepMatrixLineDeriv {d : ℕ} (T : OrderedRootedTree d)
    (x v : Fin d → ℝ) (t : ℝ) : Mat (d + 1) :=
  (orderedTreeRealPrefix T (sweepLine x v t) d).1 *
    orderedTreeTangentPrefix T (sweepLine x v t) v d

theorem matrixHasDerivAt_orderedTreeSweepMatrixLine {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ) (t : ℝ) :
    MatrixHasDerivAt (orderedTreeSweepMatrixLine T x v)
      (orderedTreeSweepMatrixLineDeriv T x v t) t :=
  matrixHasDerivAt_orderedTreeRealPrefix_line T x v t d le_rfl

theorem hasDerivAt_frobeniusPairing_orderedTreeSweepMatrixLine {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    (D : Mat (d + 1)) (t : ℝ) :
    HasDerivAt
      (fun s ↦ frobeniusPairing D (orderedTreeSweepMatrixLine T x v s))
      (frobeniusPairing D (orderedTreeSweepMatrixLineDeriv T x v t)) t := by
  have hM := matrixHasDerivAt_orderedTreeSweepMatrixLine T x v t
  unfold frobeniusPairing
  apply HasDerivAt.fun_sum
  intro p _
  have hp := (hM p.1 p.2).1.hasDerivAt.congr_deriv (hM p.1 p.2).2
  exact hp.const_mul (D p.1 p.2)

/-- Chord length along a simultaneous real lift has the same sharp speed
bound for every ordered tree. -/
theorem frobenius_norm_orderedTreeSweepMatrixLine_sub_le {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hv : ∀ i, |v i| ≤ a) :
    ‖orderedTreeSweepMatrixLine T x v 1 -
        orderedTreeSweepMatrixLine T x v 0‖ ≤
      Real.sqrt (2 * (d + 1 : ℝ)) * a := by
  let F : ℝ → Mat (d + 1) := orderedTreeSweepMatrixLine T x v
  let D : Mat (d + 1) := F 1 - F 0
  let C : ℝ := Real.sqrt (2 * (d + 1 : ℝ)) * a
  let g : ℝ → ℝ := fun t ↦ frobeniusPairing D (F t)
  let g' : ℝ → ℝ := fun t ↦
    frobeniusPairing D (orderedTreeSweepMatrixLineDeriv T x v t)
  have hg (t : ℝ) : HasDerivAt g (g' t) t :=
    hasDerivAt_frobeniusPairing_orderedTreeSweepMatrixLine T x v D t
  have hg' (t : ℝ) : ‖g' t‖ ≤ ‖D‖ * C := by
    change |frobeniusPairing D
      (orderedTreeSweepMatrixLineDeriv T x v t)| ≤ ‖D‖ * C
    calc
      |frobeniusPairing D (orderedTreeSweepMatrixLineDeriv T x v t)| ≤
          ‖D‖ * ‖orderedTreeSweepMatrixLineDeriv T x v t‖ :=
        abs_frobeniusPairing_le D _
      _ ≤ ‖D‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg D)
        exact frobenius_norm_orderedTreeSweepDerivative_le
          T (sweepLine x v t) v ha hv
  have hmv : ‖g 1 - g 0‖ ≤ (‖D‖ * C) * ‖(1 : ℝ) - 0‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (x := (0 : ℝ)) (y := (1 : ℝ))
      (fun t _ ↦ (hg t).hasDerivWithinAt) (fun t _ ↦ hg' t)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hleft : ‖g 1 - g 0‖ = ‖D‖ ^ 2 := by
    change ‖frobeniusPairing D (F 1) -
      frobeniusPairing D (F 0)‖ = ‖D‖ ^ 2
    rw [← frobeniusPairing_sub_right,
      show F 1 - F 0 = D by rfl,
      frobeniusPairing_self, ← frobenius_norm_sq]
    simp
  rw [hleft] at hmv
  simp only [norm_one, sub_zero, mul_one] at hmv
  change ‖D‖ ≤ C
  by_cases hD : ‖D‖ = 0
  · rw [hD]
    positivity
  · have hDpos : 0 < ‖D‖ :=
      lt_of_le_of_ne (norm_nonneg D) (Ne.symm hD)
    exact le_of_mul_le_mul_left (by simpa [pow_two] using hmv) hDpos

theorem orderedTreeSweepMatrixLine_shortest_zero {d : ℕ}
    (T : OrderedRootedTree d) (theta phi : Fin d → Real.Angle) :
    orderedTreeSweepMatrixLine T (fun i ↦ (theta i).toReal)
        (shortestAngleDisplacement theta phi) 0 =
      (orderedTreeSweep d T theta).1 := by
  rw [orderedTreeSweepMatrixLine, orderedTreeRealPrefix_full,
    sweepLine_shortest_zero]

theorem orderedTreeSweepMatrixLine_shortest_one {d : ℕ}
    (T : OrderedRootedTree d) (theta phi : Fin d → Real.Angle) :
    orderedTreeSweepMatrixLine T (fun i ↦ (theta i).toReal)
        (shortestAngleDisplacement theta phi) 1 =
      (orderedTreeSweep d T phi).1 := by
  rw [orderedTreeSweepMatrixLine, orderedTreeRealPrefix_full,
    sweepLine_shortest_one]

/-- Sup-coordinate Lipschitz property for one ordered-tree sweep. -/
def OrderedTreeSweepSupLipschitz (d : ℕ) (T : OrderedRootedTree d)
    (C : ℝ) : Prop :=
  ∀ theta phi a, (∀ i, dist (theta i) (phi i) ≤ a) →
    normalizedDistance (orderedTreeSweep d T theta)
      (orderedTreeSweep d T phi) ≤ C * a

/-- Every ordered rooted-tree sweep has the manuscript's sharp normalized
Lipschitz constant `sqrt 2`. -/
theorem orderedTreeSweepSupLipschitz_sharp (d : ℕ)
    (T : OrderedRootedTree d) (hd : 0 < d) :
    OrderedTreeSweepSupLipschitz d T (Real.sqrt 2) := by
  intro theta phi a hcoord
  have ha : 0 ≤ a :=
    dist_nonneg.trans (hcoord (⟨0, hd⟩ : Fin d))
  let x : Fin d → ℝ := fun i ↦ (theta i).toReal
  let v : Fin d → ℝ := shortestAngleDisplacement theta phi
  have hv : ∀ i, |v i| ≤ a := by
    intro i
    rw [show |v i| = dist (theta i) (phi i) by
      exact abs_shortestAngleDisplacement theta phi i]
    exact hcoord i
  have hline :=
    frobenius_norm_orderedTreeSweepMatrixLine_sub_le T x v ha hv
  have hzero : orderedTreeSweepMatrixLine T x v 0 =
      (orderedTreeSweep d T theta).1 :=
    orderedTreeSweepMatrixLine_shortest_zero T theta phi
  have hone : orderedTreeSweepMatrixLine T x v 1 =
      (orderedTreeSweep d T phi).1 :=
    orderedTreeSweepMatrixLine_shortest_one T theta phi
  have hsqrt : 0 < Real.sqrt (d + 1 : ℝ) :=
    Real.sqrt_pos.2 (by positivity)
  rw [normalizedDistance, frobeniusDistance]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    ‖(orderedTreeSweep d T theta).1 -
          (orderedTreeSweep d T phi).1‖ / Real.sqrt (d + 1 : ℝ) =
        ‖orderedTreeSweepMatrixLine T x v 1 -
          orderedTreeSweepMatrixLine T x v 0‖ /
            Real.sqrt (d + 1 : ℝ) := by
      rw [hzero, hone, norm_sub_rev]
    _ ≤ (Real.sqrt (2 * (d + 1 : ℝ)) * a) /
          Real.sqrt (d + 1 : ℝ) :=
      div_le_div_of_nonneg_right hline hsqrt.le
    _ = Real.sqrt 2 * a := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp

/-! ## The concrete ordered-tree sampler -/

/-- One tree sweep followed by an independent uniform permutation. -/
def orderedTreeSweepFactor (d : ℕ) (T : OrderedRootedTree d)
    (omega : SweepRandomness d) : OrthogonalMatrix (d + 1) :=
  orderedTreeSweep d T omega.1 * permutationOrthogonal (d + 1) omega.2

@[simp]
theorem orderedTreeSweepFactor_det (d : ℕ) (T : OrderedRootedTree d)
    (omega : SweepRandomness d) :
    Matrix.det (orderedTreeSweepFactor d T omega).1 =
      Equiv.Perm.sign omega.2 := by
  simp [orderedTreeSweepFactor, Matrix.det_mul]

theorem continuous_orderedTreeSweepFactor (d : ℕ)
    (T : OrderedRootedTree d) : Continuous (orderedTreeSweepFactor d T) := by
  exact (continuous_orderedTreeSweep d T).comp continuous_fst |>.mul
    ((continuous_permutationOrthogonal (d + 1)).comp continuous_snd)

theorem measurable_orderedTreeSweepFactor (d : ℕ)
    (T : OrderedRootedTree d) : Measurable (orderedTreeSweepFactor d T) :=
  (continuous_orderedTreeSweepFactor d T).measurable

/-- The law of a single ordered-tree sweep. -/
def orderedTreeSweepLaw (d : ℕ) (T : OrderedRootedTree d) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (sweepParameterLaw d).map
    (measurable_orderedTreeSweepFactor d T).aemeasurable

/-- Output of `m` sweeps, allowing a different deterministic ordered tree at
every step and the same deterministic insertions as the base sampler. -/
def orderedTreeProcessOutput (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega : ProcessRandomness d m) : OrthogonalMatrix (d + 1) :=
  (List.finRange m).foldl
    (fun X t ↦ A t.succ * orderedTreeSweepFactor d (T t) (omega t) * X)
    (A 0 * x)

@[simp]
theorem orderedTreeProcessOutput_zero (d : ℕ)
    (T : Fin 0 → OrderedRootedTree d)
    (A : Fin 1 → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega : ProcessRandomness d 0) :
    orderedTreeProcessOutput d 0 T A x omega = A 0 * x := rfl

theorem continuous_orderedTreeProcessOutput (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Continuous (orderedTreeProcessOutput d m T A x) := by
  unfold orderedTreeProcessOutput
  generalize hL : List.finRange m = L
  have aux : ∀ (l : List (Fin m))
      (f : ProcessRandomness d m → OrthogonalMatrix (d + 1)),
      Continuous f →
      Continuous (fun omega ↦
        l.foldl
          (fun X t ↦
            A t.succ * orderedTreeSweepFactor d (T t) (omega t) * X)
          (f omega)) := by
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
          ((continuous_orderedTreeSweepFactor d (T t)).comp
            (continuous_apply t))).mul hf
  exact aux L (fun _ ↦ A 0 * x) continuous_const

theorem measurable_orderedTreeProcessOutput (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Measurable (orderedTreeProcessOutput d m T A x) :=
  (continuous_orderedTreeProcessOutput d m T A x).measurable

/-- The output law of a deterministic sequence of ordered-tree sweeps. -/
def orderedTreeProcessLaw (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (processParameterLaw d m).map
    (measurable_orderedTreeProcessOutput d m T A x).aemeasurable

/-- The exact compact support of the ordered-tree sampler. -/
def orderedTreeProcessSupport (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : Set (OrthogonalMatrix (d + 1)) :=
  Set.range (orderedTreeProcessOutput d m T A x)

theorem isCompact_orderedTreeProcessSupport (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    IsCompact (orderedTreeProcessSupport d m T A x) := by
  simpa [orderedTreeProcessSupport] using
    isCompact_univ.image (continuous_orderedTreeProcessOutput d m T A x)

theorem measurableSet_orderedTreeProcessSupport (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MeasurableSet (orderedTreeProcessSupport d m T A x) :=
  (isCompact_orderedTreeProcessSupport d m T A x).isClosed.measurableSet

theorem orderedTreeProcessLaw_support_eq_one (d m : ℕ)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessLaw d m T A x : Measure _)
      (orderedTreeProcessSupport d m T A x) = 1 := by
  rw [orderedTreeProcessLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable
      (measurable_orderedTreeProcessOutput d m T A x).aemeasurable
      (measurableSet_orderedTreeProcessSupport d m T A x)]
  simp [orderedTreeProcessSupport]

/-- On a fixed permutation branch, the determinant of the output is
independent of all continuous angle coordinates. -/
theorem orderedTreeProcessOutput_det_eq_of_permutations_eq
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m)
    (hperm : ∀ t, (omega t).2 = (omega' t).2) :
    Matrix.det (orderedTreeProcessOutput d m T A x omega).1 =
      Matrix.det (orderedTreeProcessOutput d m T A x omega').1 := by
  unfold orderedTreeProcessOutput
  generalize hL : List.finRange m = L
  have aux : ∀ (l : List (Fin m))
      (X X' : OrthogonalMatrix (d + 1)),
      Matrix.det X.1 = Matrix.det X'.1 →
      Matrix.det
          (l.foldl
            (fun Z t ↦
              A t.succ * orderedTreeSweepFactor d (T t) (omega t) * Z) X).1 =
        Matrix.det
          (l.foldl
            (fun Z t ↦
              A t.succ * orderedTreeSweepFactor d (T t) (omega' t) * Z) X').1 := by
    intro l
    induction l with
    | nil =>
        intro X X' hX
        simpa using hX
    | cons t l ih =>
        intro X X' hX
        simp only [List.foldl_cons]
        apply ih
        change Matrix.det
            (((A t.succ).1 *
              (orderedTreeSweepFactor d (T t) (omega t)).1) * X.1) =
          Matrix.det
            (((A t.succ).1 *
              (orderedTreeSweepFactor d (T t) (omega' t)).1) * X'.1)
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]
        rw [orderedTreeSweepFactor_det, orderedTreeSweepFactor_det,
          hperm t, hX]
  exact aux L (A 0 * x) (A 0 * x) rfl

/-! ## Uniform support entropy for variable tree schedules -/

theorem normalizedDistance_foldl_orderedTreeSweeps_le
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m) (l : List (Fin m))
    (X Y : OrthogonalMatrix (d + 1)) :
    normalizedDistance
        (l.foldl
          (fun Z t ↦
            A t.succ * orderedTreeSweepFactor d (T t) (omega t) * Z) X)
        (l.foldl
          (fun Z t ↦
            A t.succ * orderedTreeSweepFactor d (T t) (omega' t) * Z) Y) ≤
      normalizedDistance X Y +
        (l.map fun t ↦
          normalizedDistance
            (orderedTreeSweepFactor d (T t) (omega t))
            (orderedTreeSweepFactor d (T t) (omega' t))).sum := by
  induction l generalizing X Y with
  | nil => simp
  | cons t l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      calc
        normalizedDistance
            (l.foldl
              (fun Z s ↦
                A s.succ * orderedTreeSweepFactor d (T s) (omega s) * Z)
              (A t.succ * orderedTreeSweepFactor d (T t) (omega t) * X))
            (l.foldl
              (fun Z s ↦
                A s.succ * orderedTreeSweepFactor d (T s) (omega' s) * Z)
              (A t.succ * orderedTreeSweepFactor d (T t) (omega' t) * Y)) ≤
          normalizedDistance
              (A t.succ * orderedTreeSweepFactor d (T t) (omega t) * X)
              (A t.succ * orderedTreeSweepFactor d (T t) (omega' t) * Y) +
            (l.map fun s ↦
              normalizedDistance
                (orderedTreeSweepFactor d (T s) (omega s))
                (orderedTreeSweepFactor d (T s) (omega' s))).sum :=
          ih _ _
        _ ≤ (normalizedDistance
                (orderedTreeSweepFactor d (T t) (omega t))
                (orderedTreeSweepFactor d (T t) (omega' t)) +
              normalizedDistance X Y) +
            (l.map fun s ↦
              normalizedDistance
                (orderedTreeSweepFactor d (T s) (omega s))
                (orderedTreeSweepFactor d (T s) (omega' s))).sum := by
          gcongr
          exact normalizedDistance_update_le _ _ _ _ _
        _ = normalizedDistance X Y +
            (normalizedDistance
                (orderedTreeSweepFactor d (T t) (omega t))
                (orderedTreeSweepFactor d (T t) (omega' t)) +
              (l.map fun s ↦
                normalizedDistance
                  (orderedTreeSweepFactor d (T s) (omega s))
                  (orderedTreeSweepFactor d (T s) (omega' s))).sum) := by
          ring

theorem normalizedDistance_orderedTreeProcessOutput_le_sum
    (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m) :
    normalizedDistance (orderedTreeProcessOutput d m T A x omega)
        (orderedTreeProcessOutput d m T A x omega') ≤
      ∑ t, normalizedDistance
        (orderedTreeSweepFactor d (T t) (omega t))
        (orderedTreeSweepFactor d (T t) (omega' t)) := by
  simpa only [orderedTreeProcessOutput, normalizedDistance_self, zero_add,
      ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange] using
    normalizedDistance_foldl_orderedTreeSweeps_le d m T A omega omega'
      (List.finRange m) (A 0 * x) (A 0 * x)

theorem normalizedDistance_orderedTreeSweepFactor_of_perm_eq
    (d : ℕ) (T : OrderedRootedTree d)
    (omega omega' : SweepRandomness d) (hperm : omega.2 = omega'.2) :
    normalizedDistance (orderedTreeSweepFactor d T omega)
        (orderedTreeSweepFactor d T omega') =
      normalizedDistance (orderedTreeSweep d T omega.1)
        (orderedTreeSweep d T omega'.1) := by
  rcases omega with ⟨theta, sigma⟩
  rcases omega' with ⟨theta', sigma'⟩
  dsimp only at hperm ⊢
  subst sigma'
  exact normalizedDistance_mul_right _ _ _

theorem normalizedDistance_orderedTreeProcessOutput_le_of_sup
    (d m : ℕ) (T : Fin m → OrderedRootedTree d) {C a : ℝ}
    (hLip : ∀ t, OrderedTreeSweepSupLipschitz d (T t) C)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega omega' : ProcessRandomness d m)
    (hcoord : ∀ t i, dist ((omega t).1 i) ((omega' t).1 i) ≤ a)
    (hperm : ∀ t, (omega t).2 = (omega' t).2) :
    normalizedDistance (orderedTreeProcessOutput d m T A x omega)
        (orderedTreeProcessOutput d m T A x omega') ≤
      (m : ℝ) * (C * a) := by
  calc
    normalizedDistance (orderedTreeProcessOutput d m T A x omega)
        (orderedTreeProcessOutput d m T A x omega') ≤
      ∑ t, normalizedDistance
        (orderedTreeSweepFactor d (T t) (omega t))
        (orderedTreeSweepFactor d (T t) (omega' t)) :=
      normalizedDistance_orderedTreeProcessOutput_le_sum
        d m T A x omega omega'
    _ = ∑ t, normalizedDistance
        (orderedTreeSweep d (T t) (omega t).1)
        (orderedTreeSweep d (T t) (omega' t).1) := by
      apply Finset.sum_congr rfl
      intro t _
      exact normalizedDistance_orderedTreeSweepFactor_of_perm_eq
        d (T t) _ _ (hperm t)
    _ ≤ ∑ _ : Fin m, C * a :=
      Finset.sum_le_sum fun t _ ↦ hLip t _ _ _ (hcoord t)
    _ = (m : ℝ) * (C * a) := by simp

/-- A gridded output for a variable ordered-tree schedule. -/
def orderedTreeProcessGridCenter (d m q : ℕ) [NeZero q]
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (g : ProcessGridIndex d m q) : OrthogonalMatrix (d + 1) :=
  orderedTreeProcessOutput d m T A x (processGridRandomness d m q g)

theorem orderedTreeProcessGridCenter_mem_support
    (d m q : ℕ) [NeZero q]
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) (g : ProcessGridIndex d m q) :
    orderedTreeProcessGridCenter d m q T A x g ∈
      orderedTreeProcessSupport d m T A x :=
  ⟨processGridRandomness d m q g, rfl⟩

def orderedTreeProcessGridCenters (d m q : ℕ) [NeZero q]
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Finset (OrthogonalMatrix (d + 1)) := by
  classical
  exact Finset.univ.image (orderedTreeProcessGridCenter d m q T A x)

theorem card_orderedTreeProcessGridCenters_le
    (d m q : ℕ) [NeZero q]
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessGridCenters d m q T A x).card ≤
      Nat.factorial (d + 1) ^ m * q ^ (m * d) := by
  classical
  calc
    (orderedTreeProcessGridCenters d m q T A x).card ≤
        (Finset.univ : Finset (ProcessGridIndex d m q)).card :=
      Finset.card_image_le
    _ = Fintype.card (ProcessGridIndex d m q) := Finset.card_univ
    _ = Nat.factorial (d + 1) ^ m * q ^ (m * d) :=
      card_processGridIndex d m q

theorem orderedTreeProcessGridCenters_isNet
    (d m q : ℕ) [NeZero q] (hq : 0 < q)
    (T : Fin m → OrderedRootedTree d) {C : ℝ}
    (hLip : ∀ t, OrderedTreeSweepSupLipschitz d (T t) C)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∀ y ∈ orderedTreeProcessSupport d m T A x,
      ∃ z ∈ orderedTreeProcessGridCenters d m q T A x,
        z ∈ orderedTreeProcessSupport d m T A x ∧
        normalizedDistance y z ≤
          (m : ℝ) * (C * (Real.pi / q)) := by
  classical
  rintro y ⟨omega, rfl⟩
  obtain ⟨g, hcoord, hperm⟩ :=
    exists_processGridRandomness_approx d m q hq omega
  refine ⟨orderedTreeProcessGridCenter d m q T A x g, ?_,
    orderedTreeProcessGridCenter_mem_support d m q T A x g, ?_⟩
  · exact Finset.mem_image.2 ⟨g, Finset.mem_univ _, rfl⟩
  · apply normalizedDistance_orderedTreeProcessOutput_le_of_sup
      d m T hLip A x omega (processGridRandomness d m q g) hcoord
    intro t
    exact (hperm t).symm

/-- The sharp finite support cover from the manuscript, uniformly over a
deterministic sequence of ordered rooted trees. -/
theorem exists_orderedTreeProcessSupport_cover_sharp
    {d : ℕ} (hd : 0 < d) {m : ℕ} (hm : 0 < m)
    {delta : ℝ} (hdelta : 0 < delta)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m *
        coverGridSize m delta ^ (m * d) ∧
      (∀ z ∈ Z, z ∈ orderedTreeProcessSupport d m T A x) ∧
      ∀ y ∈ orderedTreeProcessSupport d m T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ delta := by
  let q := coverGridSize m delta
  have hq : 0 < q := coverGridSize_pos hm hdelta
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  refine ⟨orderedTreeProcessGridCenters d m q T A x,
    card_orderedTreeProcessGridCenters_le d m q T A x, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.1 hz with ⟨g, -, rfl⟩
    exact orderedTreeProcessGridCenter_mem_support d m q T A x g
  · intro y hy
    obtain ⟨z, hzZ, _hzS, hdist⟩ :=
      orderedTreeProcessGridCenters_isNet d m q hq T
        (fun t ↦ orderedTreeSweepSupLipschitz_sharp d (T t) hd)
        A x y hy
    refine ⟨z, hzZ, ?_⟩
    exact hdist.trans (by
      simpa [q, mul_assoc] using coverGridSize_radius_le hm hdelta)

theorem exists_orderedTreeProcessSupport_cover_one_div_four_sharp
    {d : ℕ} (hd : 0 < d) {m : ℕ} (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    ∃ Z : Finset (OrthogonalMatrix (d + 1)),
      Z.card ≤ Nat.factorial (d + 1) ^ m * (40 * m) ^ (m * d) ∧
      (∀ z ∈ Z, z ∈ orderedTreeProcessSupport d m T A x) ∧
      ∀ y ∈ orderedTreeProcessSupport d m T A x,
        ∃ z ∈ Z, normalizedDistance y z ≤ (1 / 4 : ℝ) := by
  obtain ⟨Z, hcard, hZS, hnet⟩ :=
    exists_orderedTreeProcessSupport_cover_sharp hd hm
      (by norm_num : (0 : ℝ) < 1 / 4) T A x
  refine ⟨Z, ?_, hZS, hnet⟩
  exact hcard.trans (Nat.mul_le_mul_left _ <|
    Nat.pow_le_pow_left (coverGridSize_one_div_four_le m) _)

/-- The adjacent path is the ordered tree whose parent of `k+1` is `k`. -/
def pathOrderedRootedTree (d : ℕ) : OrderedRootedTree d where
  parent k := k.castSucc
  parent_lt_child _ := Fin.castSucc_lt_succ

@[simp]
theorem pathOrderedRootedTree_rotation (d : ℕ) (k : Fin d)
    (theta : Real.Angle) :
    orderedTreeRotation (pathOrderedRootedTree d) k theta =
      adjacentRotation k theta := rfl

@[simp]
theorem pathOrderedRootedTree_sweep (d : ℕ)
    (theta : Fin d → Real.Angle) :
    orderedTreeSweep d (pathOrderedRootedTree d) theta =
      adjacentSweep d theta := rfl

/-- The star is the ordered tree in which every non-root vertex has root `0`
as its parent. -/
def starOrderedRootedTree (d : ℕ) : OrderedRootedTree d where
  parent _ := 0
  parent_lt_child k := by simp

end

end RotationMixing

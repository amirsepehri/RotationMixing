import RotationMixing.OrderedTreeContraction
import RotationMixing.OrderedTreeCovariance
import RotationMixing.LocalSweepContraction

/-!
# Sharp local coupling for ordered rooted-tree sweeps

This file develops the analytic part of the ordered-tree extension.  Every
angle correction is defined from the strict sweep prefix, so the correction
is an exact triangular translation of the product Haar law on the angle
torus.
-/

open Matrix MeasureTheory Filter NormedSpace
open scoped BigOperators ENNReal NNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Circle-valued prefixes and the triangular shift -/

/-- A prefix whose angle domain contains exactly the first `k` coordinates. -/
def orderedTreePartialPrefix {d : ℕ} (T : OrderedRootedTree d)
    (k : ℕ) (hk : k ≤ d) (theta : Fin k → Real.Angle) :
    OrthogonalMatrix (d + 1) :=
  (List.finRange k).foldl
    (fun Q i ↦ orderedTreeRotation T (Fin.castLE hk i) (theta i) * Q) 1

@[simp]
theorem orderedTreePartialPrefix_zero {d : ℕ} (T : OrderedRootedTree d)
    (hk : 0 ≤ d) (theta : Fin 0 → Real.Angle) :
    orderedTreePartialPrefix T 0 hk theta = 1 := rfl

theorem continuous_orderedTreePartialPrefix {d : ℕ}
    (T : OrderedRootedTree d) (k : ℕ) (hk : k ≤ d) :
    Continuous (orderedTreePartialPrefix T k hk) := by
  unfold orderedTreePartialPrefix
  generalize hL : List.finRange k = L
  have aux : ∀ (l : List (Fin k))
      (f : (Fin k → Real.Angle) → OrthogonalMatrix (d + 1)),
      Continuous f →
      Continuous (fun theta ↦
        l.foldl
          (fun Q i ↦ orderedTreeRotation T (Fin.castLE hk i) (theta i) * Q)
          (f theta)) := by
    intro l
    induction l with
    | nil =>
        intro f hf
        simpa using hf
    | cons i l ih =>
        intro f hf
        simp only [List.foldl_cons]
        apply ih
        exact ((continuous_orderedTreeRotation T (Fin.castLE hk i)).comp
          (continuous_apply i)).mul hf
  exact aux L (fun _ ↦ 1) continuous_const

theorem orderedTreePartialPrefix_full {d : ℕ} (T : OrderedRootedTree d)
    (theta : Fin d → Real.Angle) :
    orderedTreePartialPrefix T d le_rfl theta = orderedTreeSweep d T theta := by
  unfold orderedTreePartialPrefix orderedTreeSweep
  congr 1

/-- Direct circle-valued version of the right-trivialized tree frame. -/
def orderedTreeAngleFrame {d : ℕ} (T : OrderedRootedTree d)
    (theta : Fin d → Real.Angle) (k : Fin d) : Mat (d + 1) :=
  conjugatedGenerator
    (orderedTreePartialPrefix T k.val k.isLt.le
      (prefixAngles k.isLt.le theta)).1
    (T.parent k) (orderedTreeChild k)

theorem continuous_orderedTreeAngleFrame {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreeAngleFrame T theta k) := by
  have hpref : Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreePartialPrefix T k.val k.isLt.le
        (prefixAngles k.isLt.le theta)) :=
    (continuous_orderedTreePartialPrefix T k.val k.isLt.le).comp
      (continuous_pi fun i ↦ continuous_apply (Fin.castLE k.isLt.le i))
  unfold orderedTreeAngleFrame conjugatedGenerator
  exact ((hpref.subtype_val.matrix_transpose.mul continuous_const).mul
    hpref.subtype_val)

theorem orderedTreePartialPrefix_eq_realPrefix {d : ℕ}
    (T : OrderedRootedTree d) (x : Fin d → ℝ)
    (k : ℕ) (hk : k ≤ d) :
    orderedTreePartialPrefix T k hk
        (prefixAngles hk (fun i ↦ (x i : Real.Angle))) =
      orderedTreeRealPrefix T x k := by
  unfold orderedTreePartialPrefix orderedTreeRealPrefix
  have htake : (List.finRange d).take k =
      (List.finRange k).map (Fin.castLE hk) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hk]
    · intro i hi hj
      apply Fin.ext
      simp
  rw [htake, List.foldl_map]
  congr 1

theorem orderedTreeAngleFrame_eq_realFrame {d : ℕ}
    (T : OrderedRootedTree d) (theta : Fin d → Real.Angle) (k : Fin d) :
    orderedTreeAngleFrame T theta k =
      orderedTreeFrame T (fun i ↦ (theta i).toReal) k := by
  have hpref :
      orderedTreePartialPrefix T k.val k.isLt.le
          (prefixAngles k.isLt.le theta) =
        orderedTreeRealPrefix T (fun i ↦ (theta i).toReal) k.val := by
    simpa using orderedTreePartialPrefix_eq_realPrefix T
      (fun i ↦ (theta i).toReal) k.val k.isLt.le
  unfold orderedTreeAngleFrame
  calc
    conjugatedGenerator
        (orderedTreePartialPrefix T k.val k.isLt.le
          (prefixAngles k.isLt.le theta)).1
        (T.parent k) (orderedTreeChild k) =
      conjugatedGenerator
        (orderedTreeRealPrefix T (fun i ↦ (theta i).toReal) k.val).1
        (T.parent k) (orderedTreeChild k) := by rw [hpref]
    _ = orderedTreeFrame T (fun i ↦ (theta i).toReal) k :=
      conjugatedGenerator_orderedTreeRealPrefix T _ k

theorem hsInner_orderedTreeAngleFrame {d : ℕ}
    (T : OrderedRootedTree d) (theta : Fin d → Real.Angle) (k l : Fin d) :
    hsInner (orderedTreeAngleFrame T theta k)
        (orderedTreeAngleFrame T theta l) = if k = l then 1 else 0 := by
  simp only [orderedTreeAngleFrame_eq_realFrame]
  exact hsInner_orderedTreeFrame T _ k l

/-- Projection coefficient used to correct one tree-sweep angle. -/
def orderedTreeProjectionCoefficient {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (theta : Fin d → Real.Angle) (k : Fin d) : ℝ :=
  hsInner A (orderedTreeAngleFrame T theta k)

/-- The coupled angle vector.  Coordinate `k` depends only on coordinates
strictly preceding `k`. -/
def orderedTreeCoupledAngles {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (h : ℝ) (theta : Fin d → Real.Angle) :
    Fin d → Real.Angle :=
  fun k ↦ theta k +
    ((-h * orderedTreeProjectionCoefficient T A theta k : ℝ) : Real.Angle)

/-- Recursive bundle witnessing triangularity of the tree angle shift. -/
def orderedTreeCouplingTriangularAux {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (h : ℝ) :
    (k : ℕ) → (hk : k ≤ d) → TriangularMap Real.Angle k
  | 0, _ => .nil
  | k + 1, hk =>
      .snoc (orderedTreeCouplingTriangularAux T A h k (by omega))
        (fun eta ↦
          ((-h * hsInner A
            (conjugatedGenerator
              (orderedTreePartialPrefix T k (by omega) eta).1
              (T.parent ⟨k, by omega⟩) (orderedTreeChild ⟨k, by omega⟩)) : ℝ) :
            Real.Angle))
        (by
          apply Continuous.measurable
          have hp := continuous_orderedTreePartialPrefix T k (by omega)
          have hframe : Continuous (fun eta : Fin k → Real.Angle ↦
              conjugatedGenerator
                (orderedTreePartialPrefix T k (by omega) eta).1
                (T.parent ⟨k, by omega⟩) (orderedTreeChild ⟨k, by omega⟩)) := by
            unfold conjugatedGenerator
            exact ((hp.subtype_val.matrix_transpose.mul continuous_const).mul
              hp.subtype_val)
          have hi : Continuous (fun eta : Fin k → Real.Angle ↦
              hsInner A
                (conjugatedGenerator
                  (orderedTreePartialPrefix T k (by omega) eta).1
                  (T.parent ⟨k, by omega⟩)
                  (orderedTreeChild ⟨k, by omega⟩))) := by
            unfold hsInner
            fun_prop
          exact continuous_quotient_mk'.comp (continuous_const.mul hi))

def orderedTreeCouplingTriangular {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (h : ℝ) : TriangularMap Real.Angle d :=
  orderedTreeCouplingTriangularAux T A h d le_rfl

/-- Prefix formula for the recursively bundled triangular map. -/
def orderedTreeCoupledAnglesPrefix {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (h : ℝ) (k : ℕ) (hk : k ≤ d)
    (theta : Fin k → Real.Angle) : Fin k → Real.Angle :=
  fun i ↦ theta i +
    ((-h * hsInner A
      (conjugatedGenerator
        (orderedTreePartialPrefix T i.val (by omega)
          (prefixAngles i.isLt.le theta)).1
        (T.parent ⟨i.val, by omega⟩)
        (orderedTreeChild ⟨i.val, by omega⟩)) : ℝ) : Real.Angle)

theorem orderedTreeCouplingTriangularAux_apply {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ)
    (k : ℕ) (hk : k ≤ d) (theta : Fin k → Real.Angle) :
    orderedTreeCouplingTriangularAux T A h k hk theta =
      orderedTreeCoupledAnglesPrefix T A h k hk theta := by
  induction k with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      apply (finSnocEquiv Real.Angle k).injective
      simp only [orderedTreeCouplingTriangularAux]
      rw [TriangularMap.finSnocEquiv_apply_snoc]
      apply Prod.ext
      · funext i
        rw [ih (by omega)]
        simp [orderedTreeCoupledAnglesPrefix, prefixAngles,
          finSnocEquiv_fst_apply_angle]
        rw [prefixAngles_finSnocEquiv_fst]
      · simp [finSnocEquiv_snd_apply_angle,
          orderedTreeCoupledAnglesPrefix, prefixAngles,
          finSnocEquiv_fst_apply_angle]
        rw [show (finSnocEquiv Real.Angle k theta).1 =
            prefixAngles (Nat.le_refl k)
              (finSnocEquiv Real.Angle k theta).1 by rfl,
          prefixAngles_finSnocEquiv_fst]

theorem orderedTreeCouplingTriangular_apply {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ)
    (theta : Fin d → Real.Angle) :
    orderedTreeCouplingTriangular T A h theta =
      orderedTreeCoupledAngles T A h theta := by
  rw [orderedTreeCouplingTriangular,
    orderedTreeCouplingTriangularAux_apply]
  funext k
  rfl

/-- Exact invariance of the independent product-uniform angle law. -/
theorem measurePreserving_orderedTreeCoupledAngles {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) (h : ℝ) :
    MeasurePreserving (orderedTreeCoupledAngles T A h)
      (Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle))
      (Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)) := by
  have heq : orderedTreeCoupledAngles T A h =
      orderedTreeCouplingTriangular T A h := by
    funext theta
    exact (orderedTreeCouplingTriangular_apply T A h theta).symm
  rw [heq]
  exact (orderedTreeCouplingTriangular T A h).measurePreserving_haarAddCircle

/-! ## Infinitesimal residual -/

def orderedTreeResidual {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (theta : Fin d → Real.Angle) : Mat (d + 1) :=
  A - ∑ k, orderedTreeProjectionCoefficient T A theta k •
    orderedTreeAngleFrame T theta k

theorem hsNormSq_orderedTreeResidual {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (theta : Fin d → Real.Angle) :
    hsNormSq (orderedTreeResidual T A theta) =
      hsNormSq A - ∑ k, (orderedTreeProjectionCoefficient T A theta k) ^ 2 := by
  let F : Fin d → Mat (d + 1) := orderedTreeAngleFrame T theta
  let a : Fin d → ℝ := orderedTreeProjectionCoefficient T A theta
  have hAF (k : Fin d) : hsInner A (F k) = a k := rfl
  have hFA (k : Fin d) : hsInner (F k) A = a k := by
    rw [hsInner_comm, hAF]
  have hsumF (k : Fin d) : hsInner (F k) (∑ l, a l • F l) = a k := by
    rw [hsInner_sum_right]
    simp_rw [hsInner_smul_right]
    have horth (l : Fin d) : hsInner (F k) (F l) = if k = l then 1 else 0 :=
      hsInner_orderedTreeAngleFrame T theta k l
    simp_rw [horth]
    simp
  change hsNormSq (A - ∑ k, a k • F k) = hsNormSq A - ∑ k, (a k) ^ 2
  simp only [hsNormSq, sub_eq_add_neg, hsInner_add_left, hsInner_add_right]
  have hnegL (B C : Mat (d + 1)) : hsInner (-B) C = -hsInner B C := by
    rw [← neg_one_smul ℝ B, hsInner_smul_left]
    ring
  have hnegR (B C : Mat (d + 1)) : hsInner B (-C) = -hsInner B C := by
    rw [← neg_one_smul ℝ C, hsInner_smul_right]
    ring
  simp only [hnegL, hnegR]
  rw [hsInner_sum_right, hsInner_sum_left, hsInner_sum_left]
  simp_rw [hsInner_smul_right, hsInner_smul_left, hAF, hFA, hsumF]
  ring

/-! ## Genuine Frobenius-space differentiation -/

/- The ambient matrix type also has its product topology available.  Calculus
below is performed in the topology induced by the Frobenius norm, so we choose
that side of the harmless finite-dimensional instance diamond explicitly. -/
local instance orderedTreeFrobeniusMatrixAddCommGroup (N : ℕ) :
    AddCommGroup (Mat N) :=
  Matrix.frobeniusNormedAddCommGroup.toAddCommGroup

local instance orderedTreeFrobeniusMatrixModule (N : ℕ) : Module ℝ (Mat N) :=
  Matrix.frobeniusNormedSpace.toModule

local instance orderedTreeFrobeniusMatrixMetricSpace (N : ℕ) :
    MetricSpace (Mat N) :=
  @NormedAddCommGroup.toMetricSpace _ Matrix.frobeniusNormedAddCommGroup

local instance orderedTreeFrobeniusMatrixPseudoMetricSpace (N : ℕ) :
    PseudoMetricSpace (Mat N) :=
  @MetricSpace.toPseudoMetricSpace _ (orderedTreeFrobeniusMatrixMetricSpace N)

local instance orderedTreeFrobeniusMatrixUniformSpace (N : ℕ) :
    UniformSpace (Mat N) :=
  @PseudoMetricSpace.toUniformSpace _
    (orderedTreeFrobeniusMatrixPseudoMetricSpace N)

local instance orderedTreeFrobeniusMatrixTopologicalSpace (N : ℕ) :
    TopologicalSpace (Mat N) :=
  @UniformSpace.toTopologicalSpace _
    (orderedTreeFrobeniusMatrixUniformSpace N)

theorem hasDerivAt_orderedTreeRotation_line_matrix {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d)
    (x v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦
        (orderedTreeRotation T k (sweepLine x v s k : Real.Angle)).1)
      (v k •
        ((orderedTreeRotation T k (sweepLine x v t k : Real.Angle)).1 *
          E (T.parent k) (orderedTreeChild k))) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ sweepLine x v s k) (v k) t := by
    simpa [sweepLine, mul_comm] using
      ((hasDerivAt_id t).mul_const (v k)).const_add (x k)
  have hrot := hasDerivAt_angleCoordRot_coe_matrix
    (T.parent k) (orderedTreeChild k) (T.parent_ne_child k)
    (sweepLine x v t k)
  have hcomp := hrot.scomp t hline
  simpa only [orderedTreeFrobeniusMatrixAddCommGroup,
    orderedTreeFrobeniusMatrixModule,
    orderedTreeFrobeniusMatrixTopologicalSpace, Function.comp_def,
    orderedTreeRotation, angleOrthogonal, Matrix.smul_apply, smul_eq_mul,
    mul_comm] using hcomp

theorem hasDerivAt_orderedTreeRealPrefix_line_matrix {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    (t : ℝ) (k : ℕ) (hk : k ≤ d) :
    HasDerivAt
      (fun s ↦ (orderedTreeRealPrefix T (sweepLine x v s) k).1)
      ((orderedTreeRealPrefix T (sweepLine x v t) k).1 *
        orderedTreeTangentPrefix T (sweepLine x v t) v k) t := by
  induction k with
  | zero =>
      simpa [orderedTreeRealPrefix_zero,
        orderedTreeTangentPrefix_zero] using
        (hasDerivAt_const t (1 : Mat (d + 1)))
  | succ k ih =>
      have hkd : k < d := by omega
      have ih' := ih (by omega : k ≤ d)
      have hrot := hasDerivAt_orderedTreeRotation_line_matrix
        T (⟨k, hkd⟩ : Fin d) x v t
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
      have hQQ : Q * Qᵀ = 1 := by simpa [Q] using horth
      have htransport : (R * Q) * (Qᵀ * G * Q) = (R * G) * Q := by
        calc
          (R * Q) * (Qᵀ * G * Q) = (R * (Q * Qᵀ)) * G * Q := by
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
          (R * Q) * (S + c • (Qᵀ * G * Q))
        calc
          (c • (R * G)) * Q + R * (Q * S) =
              c • ((R * G) * Q) + (R * Q) * S := by
            rw [smul_mul_assoc, Matrix.mul_assoc R Q S]
          _ = (R * Q) * S + c • ((R * G) * Q) := add_comm _ _
          _ = (R * Q) * (S + c • (Qᵀ * G * Q)) := by
            rw [Matrix.mul_add, mul_smul_comm, htransport]
      exact hmul.congr_deriv hmatrix

theorem orderedTreeTangentPrefix_eq_listSum {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ)
    (k : ℕ) (hk : k ≤ d) :
    orderedTreeTangentPrefix T x v k =
      (((List.finRange d).take k).map
        (fun i ↦ v i • orderedTreeFrame T x i)).sum := by
  induction k with
  | zero => simp [orderedTreeTangentPrefix]
  | succ k ih =>
      have hkd : k < d := by omega
      rw [orderedTreeTangentPrefix_succ T x v k hkd, ih (by omega)]
      rw [← List.take_append_getElem (l := List.finRange d) (i := k) (by simpa)]
      simp

theorem orderedTreeTangentPrefix_full_eq_sum {d : ℕ}
    (T : OrderedRootedTree d) (x v : Fin d → ℝ) :
    orderedTreeTangentPrefix T x v d =
      ∑ k, v k • orderedTreeFrame T x k := by
  rw [orderedTreeTangentPrefix_eq_listSum T x v d le_rfl]
  have htake : (List.finRange d).take d = List.finRange d := by simp
  rw [htake, ← List.sum_toFinset _ (List.nodup_finRange d),
    List.toFinset_finRange]

/-- Velocity of the triangular correction in real lifts. -/
def orderedTreeCouplingAngleVelocity {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (theta : Fin d → Real.Angle) (k : Fin d) : ℝ :=
  -orderedTreeProjectionCoefficient T A theta k

theorem orderedTreeCoupledAngles_eq_sweepLine {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) :
    orderedTreeCoupledAngles T A h theta = fun k ↦
      ((sweepLine (fun i ↦ (theta i).toReal)
        (orderedTreeCouplingAngleVelocity T A theta) h k : ℝ) :
          Real.Angle) := by
  funext k
  simp only [orderedTreeCoupledAngles, sweepLine,
    orderedTreeCouplingAngleVelocity]
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal]
  congr 1
  ring

theorem orderedTreeSweep_coupledAngles_eq_matrixLine {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) :
    (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1 =
      orderedTreeSweepMatrixLine T (fun i ↦ (theta i).toReal)
        (orderedTreeCouplingAngleVelocity T A theta) h := by
  rw [orderedTreeSweepMatrixLine, orderedTreeRealPrefix_full,
    orderedTreeCoupledAngles_eq_sweepLine]

theorem hasDerivAt_orderedTreeSweep_coupledAngles {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) :
    HasDerivAt
      (fun h : ℝ ↦
        (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1)
      ((orderedTreeSweep d T theta).1 *
        (-(∑ k, orderedTreeProjectionCoefficient T A theta k •
          orderedTreeAngleFrame T theta k))) 0 := by
  let x : Fin d → ℝ := fun i ↦ (theta i).toReal
  let v : Fin d → ℝ := orderedTreeCouplingAngleVelocity T A theta
  have hline := hasDerivAt_orderedTreeRealPrefix_line_matrix
    T x v 0 d le_rfl
  have hline' : HasDerivAt
      (fun h : ℝ ↦
        (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1)
      ((orderedTreeRealPrefix T (sweepLine x v 0) d).1 *
        orderedTreeTangentPrefix T (sweepLine x v 0) v d) 0 := by
    apply hline.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun h ↦ by
      change (orderedTreeSweep d T
          (orderedTreeCoupledAngles T A h theta)).1 =
        (orderedTreeRealPrefix T (sweepLine x v h) d).1
      rw [orderedTreeSweep_coupledAngles_eq_matrixLine]
      rfl
  apply hline'.congr_deriv
  have hzero : sweepLine x v 0 = x := by
    funext i
    simp [sweepLine]
  rw [hzero, orderedTreeTangentPrefix_full_eq_sum,
    orderedTreeRealPrefix_full]
  have htheta : (fun i ↦ ((x i : ℝ) : Real.Angle)) = theta := by
    funext i
    simpa [x] using Real.Angle.coe_toReal (theta i)
  rw [htheta]
  simp only [x]
  simp_rw [← orderedTreeAngleFrame_eq_realFrame T theta]
  simp only [v, orderedTreeCouplingAngleVelocity]
  rw [← Finset.sum_neg_distrib]
  simp only [neg_smul]

def orderedTreeShiftedSweepVelocity {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (theta : Fin d → Real.Angle) (h : ℝ) : Mat (d + 1) :=
  (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1 *
    (∑ k, orderedTreeCouplingAngleVelocity T A theta k •
      orderedTreeAngleFrame T (orderedTreeCoupledAngles T A h theta) k)

theorem hasDerivAt_orderedTreeSweep_coupledAngles_at {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) (t : ℝ) :
    HasDerivAt
      (fun h : ℝ ↦
        (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1)
      (orderedTreeShiftedSweepVelocity T A theta t) t := by
  let x : Fin d → ℝ := fun i ↦ (theta i).toReal
  let v : Fin d → ℝ := orderedTreeCouplingAngleVelocity T A theta
  have hline := hasDerivAt_orderedTreeRealPrefix_line_matrix
    T x v t d le_rfl
  have hline' : HasDerivAt
      (fun h : ℝ ↦
        (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1)
      ((orderedTreeRealPrefix T (sweepLine x v t) d).1 *
        orderedTreeTangentPrefix T (sweepLine x v t) v d) t := by
    apply hline.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun h ↦ by
      change (orderedTreeSweep d T
          (orderedTreeCoupledAngles T A h theta)).1 =
        (orderedTreeRealPrefix T (sweepLine x v h) d).1
      rw [orderedTreeSweep_coupledAngles_eq_matrixLine]
      rfl
  apply hline'.congr_deriv
  rw [orderedTreeTangentPrefix_full_eq_sum,
    orderedTreeRealPrefix_full]
  have hangles : (fun i ↦ ((sweepLine x v t i : ℝ) : Real.Angle)) =
      orderedTreeCoupledAngles T A t theta :=
    (orderedTreeCoupledAngles_eq_sweepLine T A theta t).symm
  rw [hangles]
  have hframe (k : Fin d) :
      orderedTreeFrame T (sweepLine x v t) k =
        orderedTreeAngleFrame T
          (orderedTreeCoupledAngles T A t theta) k := by
    rw [← conjugatedGenerator_orderedTreeRealPrefix]
    unfold orderedTreeAngleFrame
    congr 1
    have hpref :
        orderedTreeRealPrefix T (sweepLine x v t) k.val =
          orderedTreePartialPrefix T k.val k.isLt.le
            (prefixAngles k.isLt.le
              (orderedTreeCoupledAngles T A t theta)) := by
      calc
        orderedTreeRealPrefix T (sweepLine x v t) k.val =
            orderedTreePartialPrefix T k.val k.isLt.le
              (prefixAngles k.isLt.le
                (fun i ↦ ((sweepLine x v t i : ℝ) : Real.Angle))) :=
          (orderedTreePartialPrefix_eq_realPrefix T
            (sweepLine x v t) k.val k.isLt.le).symm
        _ = orderedTreePartialPrefix T k.val k.isLt.le
              (prefixAngles k.isLt.le
                (orderedTreeCoupledAngles T A t theta)) := by
          rw [hangles]
    exact congrArg Subtype.val hpref
  simp_rw [hframe]
  rfl

/-! ## Compact-uniform first-order control -/

theorem continuous_orderedTreeAngleFrame_frobenius {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreeAngleFrame T theta k) := by
  apply continuous_matrix_frobenius_of_apply
  intro i j
  exact (continuous_orderedTreeAngleFrame T k).matrix_elem i j

theorem continuous_orderedTreeSweep_coe_frobenius {d : ℕ}
    (T : OrderedRootedTree d) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      (orderedTreeSweep d T theta).1) := by
  apply continuous_matrix_frobenius_of_apply
  intro i j
  exact (continuous_orderedTreeSweep d T).subtype_val.matrix_elem i j

theorem continuous_orderedTreeProjectionCoefficient_joint {d : ℕ}
    (T : OrderedRootedTree d) (k : Fin d) :
    Continuous (fun p : Mat (d + 1) × (Fin d → Real.Angle) ↦
      orderedTreeProjectionCoefficient T p.1 p.2 k) := by
  have hframe : Continuous (fun p :
      Mat (d + 1) × (Fin d → Real.Angle) ↦
      orderedTreeAngleFrame T p.2 k) :=
    (continuous_orderedTreeAngleFrame_frobenius T k).comp continuous_snd
  rw [show (fun p : Mat (d + 1) × (Fin d → Real.Angle) ↦
      orderedTreeProjectionCoefficient T p.1 p.2 k) =
    fun p ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
      p.1 i j * orderedTreeAngleFrame T p.2 k i j by
      funext p
      exact hsInner_eq_sum _ _]
  fun_prop

theorem continuous_orderedTreeCoupledAngles_joint {d : ℕ}
    (T : OrderedRootedTree d) :
    Continuous (fun p : (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      orderedTreeCoupledAngles T p.1.1 p.2 p.1.2) := by
  apply continuous_pi
  intro k
  have htheta : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦ p.1.2 k) :=
    (continuous_apply k).comp continuous_fst.snd
  have hinner : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      orderedTreeProjectionCoefficient T p.1.1 p.1.2 k) :=
    (continuous_orderedTreeProjectionCoefficient_joint T k).comp continuous_fst
  unfold orderedTreeCoupledAngles
  exact htheta.add (continuous_quotient_mk'.comp
    (continuous_snd.neg.mul hinner))

theorem continuous_orderedTreeShiftedSweepVelocity_joint {d : ℕ}
    (T : OrderedRootedTree d) :
    Continuous (fun p : (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      orderedTreeShiftedSweepVelocity T p.1.1 p.1.2 p.2) := by
  let cpl := fun p : (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
    orderedTreeCoupledAngles T p.1.1 p.2 p.1.2
  have hcpl : Continuous cpl := continuous_orderedTreeCoupledAngles_joint T
  have hQ : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      (orderedTreeSweep d T (cpl p)).1) :=
    (continuous_orderedTreeSweep_coe_frobenius T).comp hcpl
  have hsum : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      ∑ k, orderedTreeCouplingAngleVelocity T p.1.1 p.1.2 k •
        orderedTreeAngleFrame T (cpl p) k) := by
    apply continuous_finsetSum
    intro k _
    have hv : Continuous (fun p :
        (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
        orderedTreeCouplingAngleVelocity T p.1.1 p.1.2 k) :=
      ((continuous_orderedTreeProjectionCoefficient_joint T k).comp
        continuous_fst).neg
    exact hv.smul
      ((continuous_orderedTreeAngleFrame_frobenius T k).comp hcpl)
  unfold orderedTreeShiftedSweepVelocity
  exact hQ.mul hsum

/-- Relative output of the tree-sweep triangular coupling. -/
def orderedTreeLocalRelativeOutput {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) (theta : Fin d → Real.Angle) (h : ℝ) :
    Mat (d + 1) :=
  (orderedTreeSweep d T theta).1ᵀ *
    (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1 *
      exp (h • A)

def orderedTreeLocalRelativeOutputDeriv {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) : Mat (d + 1) :=
  (orderedTreeSweep d T theta).1ᵀ *
      orderedTreeShiftedSweepVelocity T A theta h * exp (h • A) +
    ((orderedTreeSweep d T theta).1ᵀ *
      (orderedTreeSweep d T (orderedTreeCoupledAngles T A h theta)).1) *
      (exp (h • A) * A)

theorem continuous_orderedTreeLocalRelativeOutputDeriv_joint {d : ℕ}
    (T : OrderedRootedTree d) :
    Continuous (fun p : (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      orderedTreeLocalRelativeOutputDeriv T p.1.1 p.1.2 p.2) := by
  let cpl := fun p : (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
    orderedTreeCoupledAngles T p.1.1 p.2 p.1.2
  have hcpl : Continuous cpl := continuous_orderedTreeCoupledAngles_joint T
  have hQ₀ : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      (orderedTreeSweep d T p.1.2).1) :=
    (continuous_orderedTreeSweep_coe_frobenius T).comp continuous_fst.snd
  have hQ₁ : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      (orderedTreeSweep d T (cpl p)).1) :=
    (continuous_orderedTreeSweep_coe_frobenius T).comp hcpl
  have hV : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      orderedTreeShiftedSweepVelocity T p.1.1 p.1.2 p.2) :=
    continuous_orderedTreeShiftedSweepVelocity_joint T
  have hExp : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      exp (p.2 • p.1.1)) :=
    NormedSpace.exp_continuous.comp
      (continuous_snd.smul continuous_fst.fst)
  have hQ₀T : Continuous (fun p :
      (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
      (orderedTreeSweep d T p.1.2).1ᵀ) := by
    apply continuous_matrix_frobenius_of_apply
    intro i j
    simpa only [Matrix.transpose_apply] using hQ₀.matrix_elem j i
  unfold orderedTreeLocalRelativeOutputDeriv
  exact ((hQ₀T.mul hV).mul hExp).add
    ((hQ₀T.mul hQ₁).mul (hExp.mul continuous_fst.fst))

theorem hasDerivAt_orderedTreeLocalRelativeOutput_at {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) (t : ℝ) :
    HasDerivAt (orderedTreeLocalRelativeOutput T A theta)
      (orderedTreeLocalRelativeOutputDeriv T A theta t) t := by
  have hshift := hasDerivAt_orderedTreeSweep_coupledAngles_at T A theta t
  have hleft := hshift.const_mul (orderedTreeSweep d T theta).1ᵀ
  have hexp := hasDerivAt_exp_smul_const A t
  exact (hleft.mul hexp).congr_deriv
    (by simp only [orderedTreeLocalRelativeOutputDeriv])

@[simp] theorem orderedTreeLocalRelativeOutput_zero {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) :
    orderedTreeLocalRelativeOutput T A theta 0 = 1 := by
  have hc : orderedTreeCoupledAngles T A 0 theta = theta := by
    funext k
    simp [orderedTreeCoupledAngles]
  rw [orderedTreeLocalRelativeOutput, hc]
  simp only [zero_smul, exp_zero, mul_one]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mp
    (orderedTreeSweep d T theta).2

theorem hasDerivAt_orderedTreeLocalRelativeOutput_zero {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) :
    HasDerivAt (orderedTreeLocalRelativeOutput T A theta)
      (orderedTreeResidual T A theta) 0 := by
  let Q : Mat (d + 1) := (orderedTreeSweep d T theta).1
  let S : Mat (d + 1) :=
    ∑ k, orderedTreeProjectionCoefficient T A theta k •
      orderedTreeAngleFrame T theta k
  have hshift := hasDerivAt_orderedTreeSweep_coupledAngles T A theta
  have hleft := hshift.const_mul Qᵀ
  have hexp := hasDerivAt_exp_smul_const A (0 : ℝ)
  have hprod := hleft.mul hexp
  have hQQ : Qᵀ * Q = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mp
      (orderedTreeSweep d T theta).2
  have hc : orderedTreeCoupledAngles T A 0 theta = theta := by
    funext k
    simp [orderedTreeCoupledAngles]
  have hderiv :
      (Qᵀ * (Q * (-S))) * exp ((0 : ℝ) • A) +
          (Qᵀ * (orderedTreeSweep d T
            (orderedTreeCoupledAngles T A 0 theta)).1) *
            (exp ((0 : ℝ) • A) * A) = A - S := by
    rw [hc]
    simp only [zero_smul, exp_zero, one_mul, mul_one]
    rw [← Matrix.mul_assoc Qᵀ Q, hQQ]
    simp only [one_mul]
    change -S + A = A + -S
    exact add_comm _ _
  apply hprod.congr_deriv
  simpa [orderedTreeLocalRelativeOutput, orderedTreeResidual, Q, S,
    sub_eq_add_neg, add_comm] using hderiv

@[simp] theorem orderedTreeLocalRelativeOutputDeriv_zero {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) :
    orderedTreeLocalRelativeOutputDeriv T A theta 0 =
      orderedTreeResidual T A theta := by
  exact (hasDerivAt_orderedTreeLocalRelativeOutput_at T A theta 0).unique
    (hasDerivAt_orderedTreeLocalRelativeOutput_zero T A theta)

theorem orderedTreeLocalRelativeOutput_uniform_taylor_on_compact {d : ℕ}
    (T : OrderedRootedTree d)
    (K : Set (Mat (d + 1) × (Fin d → Real.Angle))) (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : Mat (d + 1))
      (theta : Fin d → Real.Angle), (A, theta) ∈ K →
      ∀ h : ℝ, |h| < δ →
        ‖orderedTreeLocalRelativeOutput T A theta h - 1 -
          h • orderedTreeResidual T A theta‖ ≤ ε * |h| := by
  intro ε hε
  let G := fun p : (Mat (d + 1) × (Fin d → Real.Angle)) × ℝ ↦
    orderedTreeLocalRelativeOutputDeriv T p.1.1 p.1.2 p.2
  let S : Set ((Mat (d + 1) × (Fin d → Real.Angle)) × ℝ) :=
    K ×ˢ Set.Icc (-1) 1
  have hS : IsCompact S := hK.prod isCompact_Icc
  have huc : UniformContinuousOn G S :=
    hS.uniformContinuousOn_of_continuous
      (continuous_orderedTreeLocalRelativeOutputDeriv_joint T).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨e, he, hmod⟩ := huc ε hε
  refine ⟨min e 1, lt_min he zero_lt_one, ?_⟩
  intro A theta hparam h hh
  let D₀ : Mat (d + 1) :=
    orderedTreeLocalRelativeOutputDeriv T A theta 0
  let R : ℝ → Mat (d + 1) := fun t ↦
    orderedTreeLocalRelativeOutput T A theta t - t • D₀
  have habs : |h| < 1 := lt_of_lt_of_le hh (min_le_right e 1)
  have hh_e : |h| < e := lt_of_lt_of_le hh (min_le_left e 1)
  have hder (t : ℝ) : HasDerivAt R
      (orderedTreeLocalRelativeOutputDeriv T A theta t - D₀) t := by
    have hsmul : HasDerivAt (fun u : ℝ ↦ u • D₀) D₀ t := by
      simpa only [orderedTreeFrobeniusMatrixAddCommGroup,
        orderedTreeFrobeniusMatrixModule,
        orderedTreeFrobeniusMatrixTopologicalSpace, id_eq, one_smul] using
        (hasDerivAt_id t).smul_const D₀
    exact (hasDerivAt_orderedTreeLocalRelativeOutput_at T A theta t).sub hsmul
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc 0 h) :
      ‖orderedTreeLocalRelativeOutputDeriv T A theta t - D₀‖ ≤ ε := by
    have ht_le : |t| ≤ |h| := by
      simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc ht
    have ht_one : |t| < 1 := lt_of_le_of_lt ht_le habs
    have ht_e : |t| < e := lt_of_le_of_lt ht_le hh_e
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(abs_lt.mp ht_one).1.le, (abs_lt.mp ht_one).2.le⟩
    have hzI : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hout := hmod ((A, theta), t) ⟨hparam, htI⟩
      ((A, theta), 0) ⟨hparam, hzI⟩ (by
        rw [dist_prod_same_left, Real.dist_eq]
        simpa only [sub_zero] using ht_e)
    exact le_of_lt (by simpa only [G, D₀, dist_eq_norm] using hout)
  have hmv := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hder t).hasDerivWithinAt)
    hbound (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hnorm : ‖R h - R 0‖ =
      ‖orderedTreeLocalRelativeOutput T A theta h - 1 -
        h • orderedTreeResidual T A theta‖ := by
    simp only [R, D₀, orderedTreeLocalRelativeOutput_zero,
      orderedTreeLocalRelativeOutputDeriv_zero, zero_smul, sub_zero]
    congr 1
    abel
  rw [← hnorm]
  calc
    ‖R h - R 0‖ ≤ ε * ‖h - 0‖ := hmv
    _ = ε * |h| := by rw [sub_zero, Real.norm_eq_abs]

theorem hsNormSq_orderedTreeResidual_le {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) :
    hsNormSq (orderedTreeResidual T A theta) ≤ hsNormSq A := by
  rw [hsNormSq_orderedTreeResidual]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_orderedTreeResidual_le {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1))
    (theta : Fin d → Real.Angle) :
    ‖orderedTreeResidual T A theta‖ ≤ ‖A‖ := by
  have hsq := hsNormSq_orderedTreeResidual_le T A theta
  rw [hsNormSq_eq_half_norm_sq, hsNormSq_eq_half_norm_sq] at hsq
  nlinarith [norm_nonneg (orderedTreeResidual T A theta), norm_nonneg A]

theorem orderedTreeLocalRelativeOutput_uniform_taylor_unit {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : Mat (d + 1)), hsNormSq A = 1 →
      ∀ (theta : Fin d → Real.Angle) (h : ℝ), |h| < δ →
        ‖orderedTreeLocalRelativeOutput T A theta h - 1 -
          h • orderedTreeResidual T A theta‖ ≤ ε * |h| := by
  let K : Set (Mat (d + 1) × (Fin d → Real.Angle)) :=
    Metric.sphere (0 : Mat (d + 1)) (Real.sqrt 2) ×ˢ Set.univ
  have hK : IsCompact K := (isCompact_sphere (0 : Mat (d + 1))
    (Real.sqrt 2)).prod isCompact_univ
  intro ε hε
  obtain ⟨δ, hδ, hrem⟩ :=
    orderedTreeLocalRelativeOutput_uniform_taylor_on_compact T K hK ε hε
  refine ⟨δ, hδ, ?_⟩
  intro A hA theta h hh
  apply hrem A theta
  · refine ⟨?_, Set.mem_univ theta⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖A‖ ^ 2 = 2 := by
      rw [hsNormSq_eq_half_norm_sq] at hA
      linarith
    exact (sq_eq_sq₀ (norm_nonneg A) (Real.sqrt_nonneg 2)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      exact hsq)
  · exact hh

/-! ## Intrinsic form of the local estimate -/

/-- Relative output bundled as an orthogonal matrix. -/
def orderedTreeLocalRelativeOrthogonal {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) : OrthogonalMatrix (d + 1) :=
  (orderedTreeSweep d T theta)⁻¹ *
    orderedTreeSweep d T (orderedTreeCoupledAngles T A.1 h theta) *
      skewExp (smulSkewMatrix h A)

@[simp] theorem orderedTreeLocalRelativeOrthogonal_coe {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) :
    (orderedTreeLocalRelativeOrthogonal T A theta h).1 =
      orderedTreeLocalRelativeOutput T A.1 theta h := by
  simp [orderedTreeLocalRelativeOrthogonal,
    orderedTreeLocalRelativeOutput, smulSkewMatrix,
    Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

theorem orderedTreeFrobeniusLocalLog_uniform_taylor_unit {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ (theta : Fin d → Real.Angle) (h : ℝ),
      |h| < δ →
        ‖frobeniusOrthogonalLocalLog
            (orderedTreeLocalRelativeOrthogonal T A theta h) -
          h • orderedTreeResidual T A.1 theta‖ ≤ ε * |h| := by
  intro ε hε
  have hsqrt : 0 < Real.sqrt 2 + 1 := by positivity
  let c : ℝ := ε / (2 * (Real.sqrt 2 + 1))
  have hc : 0 < c := div_pos hε (mul_pos (by norm_num) hsqrt)
  have hlogEvent := eventually_frobeniusLocalExpInverse_linear_error
    (d + 1) hc
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp hlogEvent
  obtain ⟨δ₁, hδ₁, hremOne⟩ :=
    orderedTreeLocalRelativeOutput_uniform_taylor_unit T 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hremHalf⟩ :=
    orderedTreeLocalRelativeOutput_uniform_taylor_unit T (ε / 2) (half_pos hε)
  let δ := min δ₁ (min δ₂ (ρ / (Real.sqrt 2 + 1)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min hδ₁ (lt_min hδ₂ (div_pos hρ hsqrt))
  refine ⟨δ, hδ, ?_⟩
  intro A hA theta h hh
  let Y := orderedTreeLocalRelativeOutput T A.1 theta h
  let R := orderedTreeResidual T A.1 theta
  have hh₁ : |h| < δ₁ := lt_of_lt_of_le hh (min_le_left _ _)
  have hh₂ : |h| < δ₂ :=
    lt_of_lt_of_le hh ((min_le_right δ₁ _).trans (min_le_left _ _))
  have hhρ : |h| < ρ / (Real.sqrt 2 + 1) :=
    lt_of_lt_of_le hh ((min_le_right δ₁ _).trans (min_le_right _ _))
  have hnormA : ‖A.1‖ = Real.sqrt 2 := by
    rw [hsNormSq_eq_half_norm_sq] at hA
    apply (sq_eq_sq₀ (norm_nonneg A.1) (Real.sqrt_nonneg 2)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hnormR : ‖R‖ ≤ Real.sqrt 2 := by
    rw [← hnormA]
    exact norm_orderedTreeResidual_le T A.1 theta
  have hrem₁ : ‖Y - 1 - h • R‖ ≤ |h| := by
    simpa only [one_mul, Y, R] using hremOne A.1 hA theta h hh₁
  have hYnorm : ‖Y - 1‖ ≤ (Real.sqrt 2 + 1) * |h| := by
    have hdecomp : Y - 1 = (Y - 1 - h • R) + h • R := by abel
    rw [hdecomp]
    calc
      ‖Y - 1 - h • R + h • R‖ ≤
          ‖Y - 1 - h • R‖ + ‖h • R‖ := norm_add_le _ _
      _ ≤ |h| + |h| * Real.sqrt 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
      _ = (Real.sqrt 2 + 1) * |h| := by ring
  have hYlt : ‖Y - 1‖ < ρ := by
    calc
      ‖Y - 1‖ ≤ (Real.sqrt 2 + 1) * |h| := hYnorm
      _ < (Real.sqrt 2 + 1) * (ρ / (Real.sqrt 2 + 1)) :=
        mul_lt_mul_of_pos_left hhρ hsqrt
      _ = ρ := by field_simp
  have hYmem : Y ∈ Metric.ball (1 : Mat (d + 1)) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hYlt
  have hlog := hρball hYmem
  have hlog' :
      ‖(localExpInverse : Mat (d + 1) → Mat (d + 1)) Y - (Y - 1)‖ ≤
        (ε / 2) * |h| := by
    calc
      ‖(localExpInverse : Mat (d + 1) → Mat (d + 1)) Y - (Y - 1)‖ ≤
          c * ‖Y - 1‖ := hlog
      _ ≤ c * ((Real.sqrt 2 + 1) * |h|) :=
        mul_le_mul_of_nonneg_left hYnorm hc.le
      _ = (ε / 2) * |h| := by
        dsimp only [c]
        field_simp
  have hrem₂ : ‖Y - 1 - h • R‖ ≤ (ε / 2) * |h| := by
    simpa only [Y, R] using hremHalf A.1 hA theta h hh₂
  have hdecompLog :
      (localExpInverse : Mat (d + 1) → Mat (d + 1)) Y - h • R =
        ((localExpInverse : Mat (d + 1) → Mat (d + 1)) Y - (Y - 1)) +
          (Y - 1 - h • R) := by abel
  change ‖(localExpInverse : Mat (d + 1) → Mat (d + 1)) Y -
    h • R‖ ≤ ε * |h|
  rw [hdecompLog]
  calc
    ‖((localExpInverse : Mat (d + 1) → Mat (d + 1)) Y - (Y - 1)) +
        (Y - 1 - h • R)‖ ≤
      ‖(localExpInverse : Mat (d + 1) → Mat (d + 1)) Y - (Y - 1)‖ +
        ‖Y - 1 - h • R‖ := norm_add_le _ _
    _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add hlog' hrem₂
    _ = ε * |h| := by ring

theorem skewIntrinsicNNDist_orderedTreeLocalRelative_sq_le {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ (theta : Fin d → Real.Angle) (h : ℝ),
      |h| < δ →
        (skewIntrinsicNNDist 1
          (orderedTreeLocalRelativeOrthogonal T A theta h) : ℝ) ^ 2 ≤
          h ^ 2 * hsNormSq (orderedTreeResidual T A.1 theta) +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
  intro ε hε
  obtain ⟨δlog, hδlog, hlogTaylor⟩ :=
    orderedTreeFrobeniusLocalLog_uniform_taylor_unit T ε hε
  have hintrinsic :=
    eventually_skewIntrinsicNNDist_one_le_frobeniusLocalLog (d + 1)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp hintrinsic
  obtain ⟨δout, hδout, houtTaylor⟩ :=
    orderedTreeLocalRelativeOutput_uniform_taylor_unit T 1 zero_lt_one
  have hsqrt : 0 < Real.sqrt 2 + 1 := by positivity
  let δ := min δlog (min δout (ρ / (Real.sqrt 2 + 1)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min hδlog (lt_min hδout (div_pos hρ hsqrt))
  refine ⟨δ, hδ, ?_⟩
  intro A hA theta h hh
  let V := orderedTreeLocalRelativeOrthogonal T A theta h
  let L := frobeniusOrthogonalLocalLog V
  let R := orderedTreeResidual T A.1 theta
  have hhlog : |h| < δlog := lt_of_lt_of_le hh (min_le_left _ _)
  have hhout : |h| < δout :=
    lt_of_lt_of_le hh ((min_le_right δlog _).trans (min_le_left _ _))
  have hhρ : |h| < ρ / (Real.sqrt 2 + 1) :=
    lt_of_lt_of_le hh ((min_le_right δlog _).trans (min_le_right _ _))
  have hnormA : ‖A.1‖ = Real.sqrt 2 := by
    rw [hsNormSq_eq_half_norm_sq] at hA
    apply (sq_eq_sq₀ (norm_nonneg A.1) (Real.sqrt_nonneg 2)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hnormR : ‖R‖ ≤ Real.sqrt 2 := by
    rw [← hnormA]
    exact norm_orderedTreeResidual_le T A.1 theta
  have houtRem :
      ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1 - h • R‖ ≤ |h| := by
    simpa only [one_mul, R] using houtTaylor A.1 hA theta h hhout
  have houtNorm : ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1‖ ≤
      (Real.sqrt 2 + 1) * |h| := by
    have hdecomp : orderedTreeLocalRelativeOutput T A.1 theta h - 1 =
        (orderedTreeLocalRelativeOutput T A.1 theta h - 1 - h • R) +
          h • R := by abel
    rw [hdecomp]
    calc
      ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1 - h • R +
          h • R‖ ≤
          ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1 - h • R‖ +
            ‖h • R‖ := norm_add_le _ _
      _ ≤ |h| + |h| * Real.sqrt 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
      _ = (Real.sqrt 2 + 1) * |h| := by ring
  have houtLt : ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1‖ < ρ := by
    calc
      ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1‖ ≤
          (Real.sqrt 2 + 1) * |h| := houtNorm
      _ < (Real.sqrt 2 + 1) * (ρ / (Real.sqrt 2 + 1)) :=
        mul_lt_mul_of_pos_left hhρ hsqrt
      _ = ρ := by field_simp
  have hVmem : V ∈ Metric.ball (1 : OrthogonalMatrix (d + 1)) ρ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    change ‖orderedTreeLocalRelativeOutput T A.1 theta h - 1‖ < ρ
    exact houtLt
  have hdist : (skewIntrinsicNNDist 1 V : ℝ) ≤ hsNorm L := by
    have hi := hρball hVmem
    change (skewIntrinsicNNDist 1 V : ℝ) ≤
      hsNorm (frobeniusOrthogonalLocalLog V) at hi
    exact hi
  have hdistSq : (skewIntrinsicNNDist 1 V : ℝ) ^ 2 ≤ hsNormSq L := by
    rw [← hsNorm_sq]
    exact (sq_le_sq₀ (NNReal.zero_le_coe) (hsNorm_nonneg _)).mpr hdist
  have hlogRem : ‖L - h • R‖ ≤ ε * |h| := by
    simpa only [V, L, R] using hlogTaylor A hA theta h hhlog
  let E := L - h • R
  have hdecompLog : L = h • R + E := by
    dsimp only [E]
    abel
  have htri : ‖L‖ ≤ |h| * ‖R‖ + ε * |h| := by
    rw [hdecompLog]
    calc
      ‖h • R + E‖ ≤ ‖h • R‖ + ‖E‖ := norm_add_le _ _
      _ ≤ |h| * ‖R‖ + ε * |h| := by
        rw [norm_smul, Real.norm_eq_abs]
        have hE : ‖E‖ ≤ ε * |h| := by simpa only [E] using hlogRem
        linarith
  have hsq : ‖L‖ ^ 2 ≤ (|h| * ‖R‖ + ε * |h|) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg
      (mul_nonneg (abs_nonneg h) (norm_nonneg R))
      (mul_nonneg hε.le (abs_nonneg h)))).mpr htri
  have hlogSq : hsNormSq L ≤
      h ^ 2 * hsNormSq R +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
    rw [hsNormSq_eq_half_norm_sq, hsNormSq_eq_half_norm_sq]
    calc
      (1 / 2 : ℝ) * ‖L‖ ^ 2 ≤
          (1 / 2 : ℝ) * (|h| * ‖R‖ + ε * |h|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = h ^ 2 * ((1 / 2 : ℝ) * ‖R‖ ^ 2) +
          (‖R‖ * ε + ε ^ 2 / 2) * h ^ 2 := by
        rw [← sq_abs h]
        ring
      _ ≤ h ^ 2 * ((1 / 2 : ℝ) * ‖R‖ ^ 2) +
          (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
        have hre : ‖R‖ * ε ≤ Real.sqrt 2 * ε :=
          mul_le_mul_of_nonneg_right hnormR hε.le
        gcongr
  exact hdistSq.trans hlogSq

/-! ## Mean-square cost and tree-frame isotropy -/

def orderedTreeLocalRelativeComponent {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) :
    OrthogonalDetComponent (d + 1) 1 :=
  ⟨orderedTreeLocalRelativeOrthogonal T A theta h, by
    simp [orderedTreeLocalRelativeOrthogonal, Matrix.det_mul,
      Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose, orderedTreeSweep_det]
    exact det_skewExp_eq_one (smulSkewMatrix h A)⟩

@[simp] theorem orderedTreeLocalRelativeComponent_val {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) :
    (orderedTreeLocalRelativeComponent T A theta h).1 =
      orderedTreeLocalRelativeOrthogonal T A theta h := rfl

@[simp] theorem dist_identity_orderedTreeLocalRelativeComponent {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1))
    (theta : Fin d → Real.Angle) (h : ℝ) :
    dist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T A theta h) =
      (skewIntrinsicNNDist 1
        (orderedTreeLocalRelativeOrthogonal T A theta h) : ℝ) := by
  rw [← coe_nndist, nndist_orthogonalDetComponent]
  rfl

theorem continuous_orderedTreeLocalRelativeOrthogonal_angles {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreeLocalRelativeOrthogonal T A theta h) := by
  have hp : Continuous (fun theta : Fin d → Real.Angle ↦
      ((A.1, theta), h)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hcpl : Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreeCoupledAngles T A.1 h theta) :=
    (continuous_orderedTreeCoupledAngles_joint T).comp hp
  unfold orderedTreeLocalRelativeOrthogonal
  exact (((continuous_orderedTreeSweep d T).inv.mul
    ((continuous_orderedTreeSweep d T).comp hcpl)).mul continuous_const)

theorem continuous_orderedTreeLocalRelativeComponent_angles {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      orderedTreeLocalRelativeComponent T A theta h) := by
  apply (orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous_iff.mpr
  exact continuous_orderedTreeLocalRelativeOrthogonal_angles T A h

/-- Mean squared intrinsic cost of the explicit tree-angle coupling. -/
def orderedTreeMeanLocalIntrinsicSq {d : ℕ} (T : OrderedRootedTree d)
    (A : SkewMatrix (d + 1)) (h : ℝ) : ℝ :=
  ∫ theta : Fin d → Real.Angle,
    dist (identityDetComponent (d + 1))
      (orderedTreeLocalRelativeComponent T A theta h) ^ 2
    ∂(Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle))

theorem continuous_orderedTreeLocalIntrinsicSqCost {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      dist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T A theta h) ^ 2) :=
  (continuous_const.dist
    (continuous_orderedTreeLocalRelativeComponent_angles T A h)).pow 2

theorem integrable_orderedTreeLocalIntrinsicSqCost {d : ℕ}
    (T : OrderedRootedTree d) (A : SkewMatrix (d + 1)) (h : ℝ) :
    Integrable (fun theta : Fin d → Real.Angle ↦
      dist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T A theta h) ^ 2)
      (Measure.pi fun _ : Fin d ↦
        (uniformAngle : Measure Real.Angle)) :=
  integrableOn_univ.mp
    (ContinuousOn.integrableOn_compact
      (μ := Measure.pi fun _ : Fin d ↦
        (uniformAngle : Measure Real.Angle))
      isCompact_univ
      (continuous_orderedTreeLocalIntrinsicSqCost T A h).continuousOn)

def orderedTreeMeanResidualEnergy {d : ℕ} (T : OrderedRootedTree d)
    (A : Mat (d + 1)) : ℝ :=
  ∫ theta : Fin d → Real.Angle,
    hsNormSq (orderedTreeResidual T A theta)
    ∂(Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle))

theorem continuous_orderedTreeResidualEnergy {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) :
    Continuous (fun theta : Fin d → Real.Angle ↦
      hsNormSq (orderedTreeResidual T A theta)) := by
  have hcoeff (k : Fin d) : Continuous
      (fun theta : Fin d → Real.Angle ↦
        orderedTreeProjectionCoefficient T A theta k) :=
    (continuous_orderedTreeProjectionCoefficient_joint T k).comp
      (continuous_const.prodMk continuous_id)
  rw [show (fun theta : Fin d → Real.Angle ↦
      hsNormSq (orderedTreeResidual T A theta)) =
      fun theta ↦ hsNormSq A - ∑ k,
        (orderedTreeProjectionCoefficient T A theta k) ^ 2 by
    funext theta
    exact hsNormSq_orderedTreeResidual T A theta]
  exact continuous_const.sub (continuous_finsetSum Finset.univ
    (fun k _ ↦ (hcoeff k).pow 2))

theorem integrable_orderedTreeResidualEnergy {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) :
    Integrable (fun theta : Fin d → Real.Angle ↦
      hsNormSq (orderedTreeResidual T A theta))
      (Measure.pi fun _ : Fin d ↦
        (uniformAngle : Measure Real.Angle)) :=
  integrableOn_univ.mp
    (ContinuousOn.integrableOn_compact
      (μ := Measure.pi fun _ : Fin d ↦
        (uniformAngle : Measure Real.Angle))
      isCompact_univ (continuous_orderedTreeResidualEnergy T A).continuousOn)

theorem orderedTreeMeanResidualEnergy_eq {d : ℕ}
    (T : OrderedRootedTree d) (A : Mat (d + 1)) :
    orderedTreeMeanResidualEnergy T A =
      hsNormSq A - orderedTreeFrameEnergy d T A := by
  let μ : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  have hsum : Integrable (fun theta : Fin d → Real.Angle ↦
      ∑ k, (orderedTreeProjectionCoefficient T A theta k) ^ 2) μ := by
    apply integrable_finsetSum
    intro k _
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact (μ := μ) isCompact_univ
        (((continuous_orderedTreeProjectionCoefficient_joint T k).comp
          (continuous_const.prodMk continuous_id)).pow 2).continuousOn)
  unfold orderedTreeMeanResidualEnergy
  change (∫ theta : Fin d → Real.Angle,
      hsNormSq (orderedTreeResidual T A theta) ∂μ) = _
  calc
    (∫ theta : Fin d → Real.Angle,
        hsNormSq (orderedTreeResidual T A theta) ∂μ) =
        ∫ theta : Fin d → Real.Angle,
          (hsNormSq A - ∑ k,
            (orderedTreeProjectionCoefficient T A theta k) ^ 2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with theta
      exact hsNormSq_orderedTreeResidual T A theta
    _ = (∫ _theta : Fin d → Real.Angle, hsNormSq A ∂μ) -
        ∫ theta : Fin d → Real.Angle,
          ∑ k, (orderedTreeProjectionCoefficient T A theta k) ^ 2 ∂μ :=
      integral_sub (integrable_const _) hsum
    _ = hsNormSq A - orderedTreeFrameEnergy d T A := by
      letI : IsProbabilityMeasure μ := by infer_instance
      rw [integral_const]
      simp
      congr 2
      funext theta
      apply Finset.sum_congr rfl
      intro k _
      rw [orderedTreeProjectionCoefficient,
        orderedTreeAngleFrame_eq_realFrame]

theorem expect_fixedParity_orderedTreeMeanResidualEnergy {d : ℕ}
    (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (A : Mat (d + 1)) (hA : Aᵀ = -A)
    {r s : Fin (d + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup d,
      orderedTreeMeanResidualEnergy T
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      (1 - 2 / ((d + 1 : ℕ) : ℝ)) * hsNormSq A := by
  simp_rw [orderedTreeMeanResidualEnergy_eq,
    hsNormSq_permuteConjugate, Finset.expect_sub_distrib]
  rw [Fintype.expect_const,
    fixedParity_orderedTreeFrame_isotropy d hd T odd A hA hrs]
  ring

theorem expect_fixedParity_orderedTreeMeanResidualEnergy_rate {d : ℕ}
    (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (A : Mat (d + 1)) (hA : Aᵀ = -A)
    {r s : Fin (d + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup d,
      orderedTreeMeanResidualEnergy T
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      contractionRate (d + 1) ^ 2 * hsNormSq A := by
  rw [expect_fixedParity_orderedTreeMeanResidualEnergy (by omega) T odd A hA hrs,
    contractionRate_sq (by omega : 3 ≤ d + 1)]

theorem orderedTreeMeanLocalIntrinsicSq_le {d : ℕ}
    (T : OrderedRootedTree d) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ h : ℝ, |h| < δ →
        orderedTreeMeanLocalIntrinsicSq T A h ≤
          h ^ 2 * orderedTreeMeanResidualEnergy T A.1 +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, hpoint⟩ :=
    skewIntrinsicNNDist_orderedTreeLocalRelative_sq_le T ε hε
  refine ⟨δ, hδ, ?_⟩
  intro A hA h hh
  let μ : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  letI : IsProbabilityMeasure μ := by infer_instance
  have hcost : Integrable (fun theta : Fin d → Real.Angle ↦
      dist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T A theta h) ^ 2) μ := by
    simpa only [μ] using integrable_orderedTreeLocalIntrinsicSqCost T A h
  have hres : Integrable (fun theta : Fin d → Real.Angle ↦
      hsNormSq (orderedTreeResidual T A.1 theta)) μ := by
    simpa only [μ] using integrable_orderedTreeResidualEnergy T A.1
  have hupper : Integrable (fun theta : Fin d → Real.Angle ↦
      h ^ 2 * hsNormSq (orderedTreeResidual T A.1 theta) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2) μ :=
    (hres.const_mul (h ^ 2)).add (integrable_const _)
  unfold orderedTreeMeanLocalIntrinsicSq orderedTreeMeanResidualEnergy
  change (∫ theta : Fin d → Real.Angle,
      dist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T A theta h) ^ 2 ∂μ) ≤
    h ^ 2 * (∫ theta : Fin d → Real.Angle,
      hsNormSq (orderedTreeResidual T A.1 theta) ∂μ) +
      (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2
  calc
    (∫ theta : Fin d → Real.Angle,
        dist (identityDetComponent (d + 1))
          (orderedTreeLocalRelativeComponent T A theta h) ^ 2 ∂μ) ≤
        ∫ theta : Fin d → Real.Angle,
          (h ^ 2 * hsNormSq (orderedTreeResidual T A.1 theta) +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2) ∂μ := by
      apply integral_mono hcost hupper
      intro theta
      simpa only [dist_identity_orderedTreeLocalRelativeComponent] using
        hpoint A hA theta h hh
    _ = h ^ 2 * (∫ theta : Fin d → Real.Angle,
          hsNormSq (orderedTreeResidual T A.1 theta) ∂μ) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
      rw [integral_add (hres.const_mul (h ^ 2)) (integrable_const _),
        integral_const_mul, integral_const]
      simp

theorem expect_correctedDirection_orderedTreeMeanLocalIntrinsicSq_uniform
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    ∀ η > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ h : ℝ, |h| < δ →
        (𝔼 sigma : ComponentEvenPermutation (d + 1),
          orderedTreeMeanLocalIntrinsicSq T
            (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
          (contractionRate (d + 1) ^ 2 + η) * h ^ 2 := by
  intro η hη
  let ε : ℝ := min 1 (η / 3)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hη (by norm_num))
  obtain ⟨δ, hδ, hmean⟩ := orderedTreeMeanLocalIntrinsicSq_le T ε hε
  have hε0 : 0 ≤ ε := hε.le
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεη : ε ≤ η / 3 := min_le_right _ _
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtMul : Real.sqrt 2 * ε ≤ 2 * ε :=
    mul_le_mul_of_nonneg_right hsqrt hε0
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have herr : Real.sqrt 2 * ε + ε ^ 2 / 2 ≤ η := by nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro A hA h hh
  calc
    (𝔼 sigma : ComponentEvenPermutation (d + 1),
        orderedTreeMeanLocalIntrinsicSq T
          (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
      (𝔼 sigma : ComponentEvenPermutation (d + 1),
        (h ^ 2 * orderedTreeMeanResidualEnergy T
            (correctedCouplingDirection d (by omega) odd A sigma).1 +
          (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2)) := by
      apply Finset.expect_le_expect
      intro sigma _
      exact hmean (correctedCouplingDirection d (by omega) odd A sigma)
        (by simpa [correctedCouplingDirection] using hA) h hh
    _ = h ^ 2 * (𝔼 sigma : ComponentEvenPermutation (d + 1),
          orderedTreeMeanResidualEnergy T
            (permuteConjugate
              (componentParityPermutation d (by omega) odd sigma) A.1)) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        Fintype.expect_const]
      simp only [correctedCouplingDirection, permutedSkewMatrix_coe]
    _ = (contractionRate (d + 1) ^ 2 +
          (Real.sqrt 2 * ε + ε ^ 2 / 2)) * h ^ 2 := by
      simp only [componentParityPermutation]
      rw [expect_fixedParity_orderedTreeMeanResidualEnergy_rate
        hd T odd A.1 A.2
        (componentFirstIndex_ne_secondIndex d (by omega)), hA]
      ring
    _ ≤ (contractionRate (d + 1) ^ 2 + η) * h ^ 2 :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl herr) (sq_nonneg h)

/-! ## The corrected tree-kernel coupling -/

/-- Apply the tree-specific triangular angle correction while sharing the
sampled fixed-parity permutation. -/
def correctedOrderedTreeCoupledRandomness
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (A : SkewMatrix (d + 1)) (h : ℝ) (omega : ComponentSweepRandomness d) :
    ComponentSweepRandomness d :=
  (orderedTreeCoupledAngles T
      (correctedCouplingDirection d hd odd A omega.2).1 h omega.1,
    omega.2)

theorem continuous_correctedOrderedTreeCoupledRandomness
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (correctedOrderedTreeCoupledRandomness d hd T odd A h) := by
  have hdirSigma : Continuous
      (fun sigma : ComponentEvenPermutation (d + 1) ↦
        (correctedCouplingDirection d hd odd A sigma).1) :=
    continuous_of_discreteTopology
  have hdir : Continuous (fun omega : ComponentSweepRandomness d ↦
      (correctedCouplingDirection d hd odd A omega.2).1) :=
    hdirSigma.comp continuous_snd
  have hp : Continuous (fun omega : ComponentSweepRandomness d ↦
      (((correctedCouplingDirection d hd odd A omega.2).1, omega.1), h)) :=
    (hdir.prodMk continuous_fst).prodMk continuous_const
  exact ((continuous_orderedTreeCoupledAngles_joint T).comp hp).prodMk
    continuous_snd

theorem measurePreserving_correctedOrderedTreeCoupledRandomness
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    MeasurePreserving (correctedOrderedTreeCoupledRandomness d hd T odd A h)
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) := by
  let μ : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  let ν : Measure (ComponentEvenPermutation (d + 1)) :=
    componentFiniteUniformProbability (ComponentEvenPermutation (d + 1))
  let g : ComponentEvenPermutation (d + 1) →
      (Fin d → Real.Angle) → (Fin d → Real.Angle) :=
    fun sigma theta ↦ orderedTreeCoupledAngles T
      (correctedCouplingDirection d hd odd A sigma).1 h theta
  have hg : Measurable (Function.uncurry g) := by
    have hdirSigma : Continuous
        (fun sigma : ComponentEvenPermutation (d + 1) ↦
          (correctedCouplingDirection d hd odd A sigma).1) :=
      continuous_of_discreteTopology
    have hdir : Continuous (fun p : ComponentEvenPermutation (d + 1) ×
        (Fin d → Real.Angle) ↦
        (correctedCouplingDirection d hd odd A p.1).1) :=
      hdirSigma.comp continuous_fst
    have hp : Continuous (fun p : ComponentEvenPermutation (d + 1) ×
        (Fin d → Real.Angle) ↦
        (((correctedCouplingDirection d hd odd A p.1).1, p.2), h)) :=
      (hdir.prodMk continuous_snd).prodMk continuous_const
    exact ((continuous_orderedTreeCoupledAngles_joint T).comp hp).measurable
  have hgmap : ∀ᵐ sigma ∂ν, Measure.map (g sigma) μ = μ :=
    Filter.Eventually.of_forall fun sigma ↦
      (measurePreserving_orderedTreeCoupledAngles T
        (correctedCouplingDirection d hd odd A sigma).1 h).map_eq
  have hskew : MeasurePreserving
      (fun p : ComponentEvenPermutation (d + 1) ×
          (Fin d → Real.Angle) ↦ (p.1, g p.1 p.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product hg hgmap
  have hswap₁ : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) :=
    Measure.measurePreserving_swap
  have hswap₂ : MeasurePreserving Prod.swap (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  have htotal := hswap₂.comp (hskew.comp hswap₁)
  have hfun : correctedOrderedTreeCoupledRandomness d hd T odd A h =
      Prod.swap ∘
        (fun p : ComponentEvenPermutation (d + 1) ×
          (Fin d → Real.Angle) ↦ (p.1, g p.1 p.2)) ∘ Prod.swap := by
    funext omega
    rfl
  rw [hfun]
  simpa only [μ, ν, componentSweepParameterLaw,
    ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_pi] using htotal

theorem nndist_correctedOrderedTreeCoupledOutput_eq_local
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ)
    (omega : ComponentSweepRandomness d) :
    nndist
        (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
        (correctedOrderedTreeComponentSweepAt d hd T odd
          (skewExpLeftComponent A h U)
          (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) =
      nndist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T
          (correctedCouplingDirection d hd odd A omega.2) omega.1 h) := by
  simp only [nndist_orthogonalDetComponent]
  change skewIntrinsicNNDist
      ((orderedTreeSweep d T omega.1 *
          permutationOrthogonal (d + 1)
            (componentParityPermutation d hd odd omega.2)) * U.1 *
        componentParityReflection d hd odd)
      ((orderedTreeSweep d T
          (orderedTreeCoupledAngles T
            (correctedCouplingDirection d hd odd A omega.2).1 h omega.1) *
          permutationOrthogonal (d + 1)
            (componentParityPermutation d hd odd omega.2)) *
          (skewExp (smulSkewMatrix h A) * U.1) *
        componentParityReflection d hd odd) =
    skewIntrinsicNNDist 1
      (orderedTreeLocalRelativeOrthogonal T
        (correctedCouplingDirection d hd odd A omega.2) omega.1 h)
  let P := permutationOrthogonal (d + 1)
    (componentParityPermutation d hd odd omega.2)
  let Q := orderedTreeSweep d T omega.1
  let Q' := orderedTreeSweep d T
    (orderedTreeCoupledAngles T
      (correctedCouplingDirection d hd odd A omega.2).1 h omega.1)
  let E := skewExp (smulSkewMatrix h A)
  let J := componentParityReflection d hd odd
  have hconj : skewExp (smulSkewMatrix h
      (correctedCouplingDirection d hd odd A omega.2)) = P * E * P⁻¹ :=
    skewExp_smul_correctedCouplingDirection d hd odd A h omega.2
  change skewIntrinsicNNDist ((Q * P) * U.1 * J)
      ((Q' * P) * (E * U.1) * J) =
    skewIntrinsicNNDist 1 (Q⁻¹ * Q' *
      skewExp (smulSkewMatrix h
        (correctedCouplingDirection d hd odd A omega.2)))
  calc
    skewIntrinsicNNDist ((Q * P) * U.1 * J)
        ((Q' * P) * (E * U.1) * J) =
      skewIntrinsicNNDist (Q * P) (Q' * P * E) := by
        rw [show (Q * P) * U.1 * J = (Q * P) * (U.1 * J) by group,
          show (Q' * P) * (E * U.1) * J =
            (Q' * P * E) * (U.1 * J) by group,
          skewIntrinsicNNDist_mul_right]
    _ = skewIntrinsicNNDist Q (Q' * (P * E * P⁻¹)) := by
      rw [← skewIntrinsicNNDist_mul_right (Q * P) (Q' * P * E) P⁻¹]
      simp [mul_assoc]
    _ = skewIntrinsicNNDist Q
        (Q' * skewExp (smulSkewMatrix h
          (correctedCouplingDirection d hd odd A omega.2))) := by rw [hconj]
    _ = skewIntrinsicNNDist 1
        (Q⁻¹ * (Q' * skewExp (smulSkewMatrix h
          (correctedCouplingDirection d hd odd A omega.2)))) := by
      simpa using
        (skewIntrinsicNNDist_mul_left Q⁻¹ Q
          (Q' * skewExp (smulSkewMatrix h
            (correctedCouplingDirection d hd odd A omega.2)))).symm
    _ = _ := by simp [mul_assoc]

theorem dist_correctedOrderedTreeCoupledOutput_eq_local
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ)
    (omega : ComponentSweepRandomness d) :
    dist
        (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
        (correctedOrderedTreeComponentSweepAt d hd T odd
          (skewExpLeftComponent A h U)
          (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) =
      dist (identityDetComponent (d + 1))
        (orderedTreeLocalRelativeComponent T
          (correctedCouplingDirection d hd odd A omega.2) omega.1 h) := by
  have hdist := congrArg (fun q : NNReal ↦ (q : ℝ))
    (nndist_correctedOrderedTreeCoupledOutput_eq_local
      d hd T odd U A h omega)
  simpa only [coe_nndist] using hdist

theorem continuous_correctedOrderedTreeCouplingSqCost
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (fun omega : ComponentSweepRandomness d ↦
      dist
        (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
        (correctedOrderedTreeComponentSweepAt d hd T odd
          (skewExpLeftComponent A h U)
          (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) ^ 2) := by
  exact ((continuous_correctedOrderedTreeComponentSweepAt d hd T odd U).dist
    ((continuous_correctedOrderedTreeComponentSweepAt d hd T odd
      (skewExpLeftComponent A h U)).comp
        (continuous_correctedOrderedTreeCoupledRandomness
          d hd T odd A h))).pow 2

theorem integrable_correctedOrderedTreeCouplingSqCost
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Integrable (fun omega : ComponentSweepRandomness d ↦
      dist
        (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
        (correctedOrderedTreeComponentSweepAt d hd T odd
          (skewExpLeftComponent A h U)
          (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) ^ 2)
      (componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d)) :=
  integrableOn_univ.mp
    (ContinuousOn.integrableOn_compact
      (μ := (componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d))) isCompact_univ
      (continuous_correctedOrderedTreeCouplingSqCost
        d hd T odd U A h).continuousOn)

theorem integral_correctedOrderedTreeCouplingSqCost_eq_expect
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    (∫ omega : ComponentSweepRandomness d,
      dist
        (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
        (correctedOrderedTreeComponentSweepAt d hd T odd
          (skewExpLeftComponent A h U)
          (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) ^ 2
      ∂(componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d))) =
      (𝔼 sigma : ComponentEvenPermutation (d + 1),
        orderedTreeMeanLocalIntrinsicSq T
          (correctedCouplingDirection d hd odd A sigma) h) := by
  let μ : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  let ν : Measure (ComponentEvenPermutation (d + 1)) :=
    componentFiniteUniformProbability (ComponentEvenPermutation (d + 1))
  let f : ComponentSweepRandomness d → ℝ := fun omega ↦
    dist
      (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
      (correctedOrderedTreeComponentSweepAt d hd T odd
        (skewExpLeftComponent A h U)
        (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) ^ 2
  have hf : Integrable f (μ.prod ν) := by
    simpa only [f, μ, ν, componentSweepParameterLaw,
      ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.toMeasure_pi] using
        integrable_correctedOrderedTreeCouplingSqCost
          d hd T odd U A h
  change (∫ omega, f omega ∂μ.prod ν) = _
  rw [integral_prod_symm f hf]
  have hinner (sigma : ComponentEvenPermutation (d + 1)) :
      (∫ theta, f (theta, sigma) ∂μ) =
        orderedTreeMeanLocalIntrinsicSq T
          (correctedCouplingDirection d hd odd A sigma) h := by
    unfold orderedTreeMeanLocalIntrinsicSq
    apply integral_congr_ae
    filter_upwards [] with theta
    unfold f
    rw [dist_correctedOrderedTreeCoupledOutput_eq_local]
  simp_rw [hinner]
  exact integral_componentFiniteUniformProbability_eq_expect
    (ComponentEvenPermutation (d + 1))
    (fun sigma ↦ orderedTreeMeanLocalIntrinsicSq T
      (correctedCouplingDirection d hd odd A sigma) h)

noncomputable def correctedOrderedTreeLocalSweepCoupling
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Coupling
      (correctedOrderedTreeComponentSweepPointLaw d hd T odd U)
      (correctedOrderedTreeComponentSweepPointLaw d hd T odd
        (skewExpLeftComponent A h U)) :=
  correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving
    d hd T odd U (skewExpLeftComponent A h U)
    (correctedOrderedTreeCoupledRandomness d hd T odd A h)
    (measurePreserving_correctedOrderedTreeCoupledRandomness
      d hd T odd A h)

theorem correctedOrderedTreeLocalSweepCoupling_pCost_two
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    (correctedOrderedTreeLocalSweepCoupling d hd T odd U A h).pCost 2 =
      ENNReal.ofReal
        (𝔼 sigma : ComponentEvenPermutation (d + 1),
          orderedTreeMeanLocalIntrinsicSq T
            (correctedCouplingDirection d hd odd A sigma) h) := by
  rw [correctedOrderedTreeLocalSweepCoupling,
    correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving_pCost_two]
  have hpoint (omega : ComponentSweepRandomness d) :
      edist
          (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
          (correctedOrderedTreeComponentSweepAt d hd T odd
            (skewExpLeftComponent A h U)
            (correctedOrderedTreeCoupledRandomness d hd T odd A h omega)) ^ 2 =
        ENNReal.ofReal
          (dist
            (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
            (correctedOrderedTreeComponentSweepAt d hd T odd
              (skewExpLeftComponent A h U)
              (correctedOrderedTreeCoupledRandomness
                d hd T odd A h omega)) ^ 2) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
  simp_rw [hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_correctedOrderedTreeCouplingSqCost d hd T odd U A h)
    (Filter.Eventually.of_forall fun omega ↦ sq_nonneg
      (dist
        (correctedOrderedTreeComponentSweepAt d hd T odd U omega)
        (correctedOrderedTreeComponentSweepAt d hd T odd
          (skewExpLeftComponent A h U)
          (correctedOrderedTreeCoupledRandomness d hd T odd A h omega))))]
  rw [integral_correctedOrderedTreeCouplingSqCost_eq_expect]

theorem expect_correctedDirection_orderedTreeRmsLocalIntrinsic_uniform
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ h : ℝ, |h| < δ →
        Real.sqrt
          (𝔼 sigma : ComponentEvenPermutation (d + 1),
            orderedTreeMeanLocalIntrinsicSq T
              (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
          (contractionRate (d + 1) + ε) * |h| := by
  intro ε hε
  obtain ⟨δ, hδ, hmean⟩ :=
    expect_correctedDirection_orderedTreeMeanLocalIntrinsicSq_uniform
      d hd T odd (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro A hA h hh
  rw [Real.sqrt_le_iff]
  constructor
  · exact mul_nonneg
      (add_nonneg (contractionRate_nonneg _) hε.le) (abs_nonneg _)
  · calc
      (𝔼 sigma : ComponentEvenPermutation (d + 1),
          orderedTreeMeanLocalIntrinsicSq T
            (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
        (contractionRate (d + 1) ^ 2 + ε ^ 2) * h ^ 2 :=
          hmean A hA h hh
      _ ≤ (contractionRate (d + 1) + ε) ^ 2 * h ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg h)
        nlinarith [mul_nonneg (contractionRate_nonneg (d + 1)) hε.le]
      _ = ((contractionRate (d + 1) + ε) * |h|) ^ 2 := by
        rw [← sq_abs h]
        ring

theorem correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_unit_local
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (A : SkewMatrix (d + 1)), hsNormSq A.1 = 1 →
        ∀ h : ℝ, |h| < δ →
          wasserstein 2
              (correctedOrderedTreeComponentSweepPointLaw
                d (by omega) T odd U)
              (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd
                (skewExpLeftComponent A h U)) ≤
            ENNReal.ofReal ((contractionRate (d + 1) + ε) * |h|) := by
  intro ε hε
  obtain ⟨δ, hδ, hrms⟩ :=
    expect_correctedDirection_orderedTreeRmsLocalIntrinsic_uniform
      d hd T odd ε hε
  refine ⟨δ, hδ, ?_⟩
  intro U A hA h hh
  let M : ℝ := 𝔼 sigma : ComponentEvenPermutation (d + 1),
    orderedTreeMeanLocalIntrinsicSq T
      (correctedCouplingDirection d (by omega) odd A sigma) h
  have hrms' : Real.sqrt M ≤
      (contractionRate (d + 1) + ε) * |h| := by
    simpa only [M] using hrms A hA h hh
  have hM : M ≤ ((contractionRate (d + 1) + ε) * |h|) ^ 2 :=
    (Real.sqrt_le_iff.mp hrms').2
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [wasserstein_two_pow_two]
  calc
    optimalCost 2
        (correctedOrderedTreeComponentSweepPointLaw
          d (by omega) T odd U)
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd
          (skewExpLeftComponent A h U)) ≤
      (correctedOrderedTreeLocalSweepCoupling
        d (by omega) T odd U A h).pCost 2 :=
        optimalCost_le_pCost 2 _
    _ = ENNReal.ofReal M := by
      rw [correctedOrderedTreeLocalSweepCoupling_pCost_two]
    _ ≤ ENNReal.ofReal
        (((contractionRate (d + 1) + ε) * |h|) ^ 2) :=
      ENNReal.ofReal_le_ofReal hM
    _ = ENNReal.ofReal
        ((contractionRate (d + 1) + ε) * |h|) ^ 2 := by
      rw [ENNReal.ofReal_pow]
      exact mul_nonneg
        (add_nonneg (contractionRate_nonneg _) hε.le) (abs_nonneg _)

/-- Uniform local edge estimate consumed by the generic ExpChain bridge. -/
theorem correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_skewExp_local
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
        wasserstein 2
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd U)
            (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd
              (skewExpDetComponent B * U)) ≤
          ENNReal.ofReal
            ((contractionRate (d + 1) + ε) * hsNorm B.1) := by
  intro ε hε
  obtain ⟨δ, hδ, hunit⟩ :=
    correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_unit_local
      d hd T odd ε hε
  refine ⟨δ, hδ, ?_⟩
  intro U B hBsmall
  by_cases hBzero : hsNorm B.1 = 0
  · have hBsq : hsNormSq B.1 = 0 := by
      rw [← hsNorm_sq, hBzero]
      norm_num
    have hBval : B.1 = 0 := (hsNormSq_eq_zero_iff B.1).mp hBsq
    have hExp : skewExp B = 1 := by
      apply Subtype.ext
      simp [skewExp, hBval]
    have hinput : skewExpDetComponent B * U = U := by
      apply Subtype.ext
      change skewExp B * U.1 = U.1
      rw [hExp, one_mul]
    rw [hinput, wasserstein_self (by norm_num)]
    simp [hBzero]
  · have hBpos : 0 < hsNorm B.1 :=
      lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm hBzero)
    have hraw := hunit U (hsNormalizeSkew B)
      (hsNormSq_hsNormalizeSkew B hBzero) (hsNorm B.1)
      (by simpa [abs_of_pos hBpos] using hBsmall)
    have hinput :
        skewExpLeftComponent (hsNormalizeSkew B) (hsNorm B.1) U =
          skewExpDetComponent B * U := by
      unfold skewExpLeftComponent
      rw [smul_hsNormalizeSkew B hBzero]
    simpa only [hinput, abs_of_pos hBpos] using hraw

/-- Sharp contraction for every ordered rooted tree. -/
theorem correctedOrderedTreeComponentParityCouplingKernel_contracts_tree
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) :
    OrderedTreeSharpComponentContraction d (by omega) T := by
  apply correctedOrderedTreeComponentParityCouplingKernel_contracts_of_local
    d hd T
  intro odd ε hε
  exact correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_skewExp_local
    d hd T odd ε hε

end

end RotationMixing

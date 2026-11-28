import RotationMixing.SharpSweepLipschitz
import RotationMixing.PermutationIsotropy
import RotationMixing.Triangular
import RotationMixing.ContinuousIsotropy
import RotationMixing.Quantitative
import RotationMixing.LocalOrthogonalLog
import RotationMixing.IntrinsicComponent
import RotationMixing.ComponentSweepKernel

/-!
# The local coupling for one adjacent-rotation sweep

This file supplies the analytic, matrix-level part of the path coupling used in
the upper bound.  The second copy of the angle vector is obtained by the exact
triangular translation from the manuscript.  We identify the derivative of the
relative output at zero and prove the exact Pythagorean residual identity.
-/

namespace RotationMixing

noncomputable section

open Matrix MeasureTheory Filter NormedSpace
open scoped BigOperators Matrix.Norms.Frobenius

/-- The first `k` factors of a sweep, parametrized directly by circle-valued
angles. -/
def angleSweepPrefix (n : ℕ) (theta : Fin n → Real.Angle) (k : ℕ) :
    OrthogonalMatrix (n + 1) :=
  ((List.finRange n).take k).foldl
    (fun Q i ↦ adjacentRotation i (theta i) * Q) 1

@[simp]
theorem angleSweepPrefix_zero (n : ℕ) (theta : Fin n → Real.Angle) :
    angleSweepPrefix n theta 0 = 1 := rfl

theorem angleSweepPrefix_succ (n : ℕ) (theta : Fin n → Real.Angle)
    (k : ℕ) (hk : k < n) :
    angleSweepPrefix n theta (k + 1) =
      adjacentRotation ⟨k, hk⟩ (theta ⟨k, hk⟩) * angleSweepPrefix n theta k := by
  rw [angleSweepPrefix, ← List.take_append_getElem
    (l := List.finRange n) (i := k) (by simpa)]
  simp [List.foldl_append, angleSweepPrefix]

theorem angleSweepPrefix_full (n : ℕ) (theta : Fin n → Real.Angle) :
    angleSweepPrefix n theta n = adjacentSweep n theta := by
  have htake : (List.finRange n).take n = List.finRange n := by simp
  simp only [angleSweepPrefix, adjacentSweep, htake]

theorem angleSweepPrefix_eq_realSweepPrefix (n : ℕ)
    (theta : Fin n → Real.Angle) (k : ℕ) :
    angleSweepPrefix n theta k =
      realSweepPrefix n (fun i ↦ (theta i).toReal) k := by
  unfold angleSweepPrefix realSweepPrefix
  congr 1
  funext Q i
  simp only [Real.Angle.coe_toReal]

/- The ambient matrix type also has its product topology available.  Calculus
below is performed in the topology induced by the Frobenius norm, so we choose
that side of the harmless finite-dimensional instance diamond explicitly. -/
local instance frobeniusMatrixAddCommGroup (N : ℕ) : AddCommGroup (Mat N) :=
  Matrix.frobeniusNormedAddCommGroup.toAddCommGroup

local instance frobeniusMatrixModule (N : ℕ) : Module ℝ (Mat N) :=
  Matrix.frobeniusNormedSpace.toModule

local instance frobeniusMatrixMetricSpace (N : ℕ) : MetricSpace (Mat N) :=
  @NormedAddCommGroup.toMetricSpace _ Matrix.frobeniusNormedAddCommGroup

local instance frobeniusMatrixPseudoMetricSpace (N : ℕ) :
    PseudoMetricSpace (Mat N) :=
  @MetricSpace.toPseudoMetricSpace _ (frobeniusMatrixMetricSpace N)

local instance frobeniusMatrixUniformSpace (N : ℕ) : UniformSpace (Mat N) :=
  @PseudoMetricSpace.toUniformSpace _ (frobeniusMatrixPseudoMetricSpace N)

local instance frobeniusMatrixTopologicalSpace (N : ℕ) :
    TopologicalSpace (Mat N) :=
  @UniformSpace.toTopologicalSpace _ (frobeniusMatrixUniformSpace N)

/-- Matrix-valued strengthening of the entrywise rotation derivative. -/
theorem hasDerivAt_angleCoordRot_coe_matrix {N : ℕ} (i j : Fin N)
    (hij : i ≠ j) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ angleCoordRot i j (t : Real.Angle))
      (angleCoordRot i j (x : Real.Angle) * E i j) x := by
  have hvel : angleCoordRot i j (x : Real.Angle) * E i j =
      Real.cos x • E i j + Real.sin x • (E i j * E i j) := by
    simp only [angleCoordRot, Real.Angle.sin_coe, Real.Angle.cos_coe,
      Matrix.add_mul, one_mul, smul_mul_assoc]
    rw [E_cube i j hij]
    module
  rw [hvel]
  simp only [angleCoordRot, Real.Angle.sin_coe, Real.Angle.cos_coe]
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin t • E i j)
      (Real.cos x • E i j) x := (Real.hasDerivAt_sin x).smul_const (E i j)
  have hcos : HasDerivAt
      (fun t : ℝ ↦ (1 - Real.cos t) • (E i j * E i j))
      (Real.sin x • (E i j * E i j)) x := by
    simpa only [frobeniusMatrixAddCommGroup, frobeniusMatrixModule,
      frobeniusMatrixTopologicalSpace, Pi.sub_apply, zero_sub, neg_neg] using
      (((hasDerivAt_const x (1 : ℝ)).sub
        (Real.hasDerivAt_cos x)).smul_const (E i j * E i j))
  have htotal := ((hasDerivAt_const x (1 : Mat N)).add hsin).add hcos
  refine (htotal.congr_deriv (by simp)).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun _ ↦ rfl

/-- Matrix-valued derivative of a coordinate rotation along an affine angle
line. -/
theorem hasDerivAt_adjacentRotation_line_matrix {n : ℕ} (i : Fin n)
    (x v : Fin n → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (adjacentRotation i (sweepLine x v s i : Real.Angle)).1)
      (v i • ((adjacentRotation i (sweepLine x v t i : Real.Angle)).1 *
        E i.castSucc i.succ)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ sweepLine x v s i) (v i) t := by
    simpa [sweepLine, mul_comm] using
      ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
  have hrot := hasDerivAt_angleCoordRot_coe_matrix i.castSucc i.succ
    (ne_of_lt Fin.castSucc_lt_succ) (sweepLine x v t i)
  have hcomp := hrot.scomp t hline
  simpa only [frobeniusMatrixAddCommGroup, frobeniusMatrixModule,
    frobeniusMatrixTopologicalSpace, Function.comp_def, adjacentRotation,
    angleOrthogonal,
    Matrix.smul_apply, smul_eq_mul, mul_comm] using hcomp

/-- Genuine Frobenius-space derivative of every partial adjacent sweep along
an affine angle line. -/
theorem hasDerivAt_realSweepPrefix_line_matrix (n : ℕ) (x v : Fin n → ℝ)
    (t : ℝ) (k : ℕ) (hk : k ≤ n) :
    HasDerivAt
      (fun s ↦ (realSweepPrefix n (sweepLine x v s) k).1)
      ((realSweepPrefix n (sweepLine x v t) k).1 *
        realSweepTangentPrefix n (sweepLine x v t) v k) t := by
  induction k with
  | zero =>
      simpa [realSweepPrefix_zero, realSweepTangentPrefix_zero] using
        (hasDerivAt_const t (1 : Mat (n + 1)))
  | succ k ih =>
      have hkn : k < n := by omega
      have ih' := ih (by omega : k ≤ n)
      have hrot := hasDerivAt_adjacentRotation_line_matrix
        (⟨k, hkn⟩ : Fin n) x v t
      have hmul := hrot.mul ih'
      simp only [realSweepPrefix_succ n _ k hkn,
        realSweepTangentPrefix_succ n _ v k hkn] at hmul ⊢
      rw [← conjugatedGenerator_realSweepPrefix n (sweepLine x v t) ⟨k, hkn⟩]
      have horth := (Matrix.mem_orthogonalGroup_iff (Fin (n + 1)) ℝ).mp
        (realSweepPrefix n (sweepLine x v t) k).2
      let R : Mat (n + 1) :=
        (adjacentRotation ⟨k, hkn⟩
          (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1
      let Q : Mat (n + 1) := (realSweepPrefix n (sweepLine x v t) k).1
      let G : Mat (n + 1) := E (Fin.castSucc ⟨k, hkn⟩) (Fin.succ ⟨k, hkn⟩)
      let S : Mat (n + 1) := realSweepTangentPrefix n (sweepLine x v t) v k
      let c : ℝ := v ⟨k, hkn⟩
      have hQQ : Q * Qᵀ = 1 := by simpa [Q] using horth
      have htransport : (R * Q) * (Qᵀ * G * Q) = (R * G) * Q := by
        calc
          (R * Q) * (Qᵀ * G * Q) = (R * (Q * Qᵀ)) * G * Q := by
            noncomm_ring
          _ = (R * G) * Q := by rw [hQQ]; simp
      have hmatrix :
          (v ⟨k, hkn⟩ •
                ((adjacentRotation ⟨k, hkn⟩
                    (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1 *
                  E (Fin.castSucc ⟨k, hkn⟩) (Fin.succ ⟨k, hkn⟩))) *
                (realSweepPrefix n (sweepLine x v t) k).1 +
              (adjacentRotation ⟨k, hkn⟩
                    (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1 *
                ((realSweepPrefix n (sweepLine x v t) k).1 *
                  realSweepTangentPrefix n (sweepLine x v t) v k) =
            ((adjacentRotation ⟨k, hkn⟩
                    (sweepLine x v t ⟨k, hkn⟩ : Real.Angle)).1 *
                (realSweepPrefix n (sweepLine x v t) k).1) *
              (realSweepTangentPrefix n (sweepLine x v t) v k +
                v ⟨k, hkn⟩ •
                  conjugatedGenerator
                    (realSweepPrefix n (sweepLine x v t) k).1
                    (Fin.castSucc ⟨k, hkn⟩) (Fin.succ ⟨k, hkn⟩)) := by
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

theorem hasDerivAt_sweepMatrixLine_matrix (n : ℕ) (x v : Fin n → ℝ)
    (t : ℝ) :
    HasDerivAt (sweepMatrixLine n x v) (sweepMatrixLineDeriv n x v t) t := by
  exact hasDerivAt_realSweepPrefix_line_matrix n x v t n le_rfl

/-- The right-trivialized frame vector belonging to angle `k`. -/
def angleSweepFrame (n : ℕ) (theta : Fin n → Real.Angle) (k : Fin n) :
    Mat (n + 1) :=
  conjugatedGenerator (angleSweepPrefix n theta k.val).1 k.castSucc k.succ

theorem angleSweepFrame_eq_sweepFrame (n : ℕ)
    (theta : Fin n → Real.Angle) (k : Fin n) :
    angleSweepFrame n theta k =
      sweepFrame n (fun i ↦ (theta i).toReal) k := by
  rw [angleSweepFrame, angleSweepPrefix_eq_realSweepPrefix,
    conjugatedGenerator_realSweepPrefix]

theorem hsInner_angleSweepFrame (n : ℕ) (theta : Fin n → Real.Angle)
    (k l : Fin n) :
    hsInner (angleSweepFrame n theta k) (angleSweepFrame n theta l) =
      if k = l then 1 else 0 := by
  simp only [angleSweepFrame_eq_sweepFrame]
  exact hsInner_sweepFrame n _ k l

/-- The coefficient used to translate the `k`th angle. -/
def sweepProjectionCoefficient (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) (k : Fin n) : ℝ :=
  hsInner A (angleSweepFrame n theta k)

/-- The manuscript's coupled angle vector, written pointwise.  Its `k`th
translation depends only on angles with index strictly smaller than `k`. -/
def coupledAngles (n : ℕ) (A : Mat (n + 1)) (h : ℝ)
    (theta : Fin n → Real.Angle) : Fin n → Real.Angle :=
  fun k ↦ theta k + ((-h * sweepProjectionCoefficient n A theta k : ℝ) : Real.Angle)

/-- The same triangular formula expressed through the manuscript's explicit
prefix vectors.  This presentation makes strict prefix-dependence manifest. -/
def manuscriptCoupledAngles (n : ℕ) (A : Mat (n + 1)) (h : ℝ)
    (theta : Fin n → Real.Angle) : Fin n → Real.Angle :=
  fun k ↦ theta k +
    ((-h * hsInner A (continuousSweepFrame n theta k) : ℝ) : Real.Angle)

/-- Recursive triangular map on the first `k` coordinates of an ambient
`n`-angle sweep. -/
def localCouplingTriangularAux (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    (k : ℕ) → (hk : k ≤ n) → TriangularMap Real.Angle k
  | 0, _ => .nil
  | k + 1, hk =>
      .snoc (localCouplingTriangularAux n A h k (by omega))
        (fun eta ↦
          ((-h * hsInner A
            (wedge (manuscriptPrefixVector n k (by omega) eta)
              (stdBasis (⟨k + 1, by omega⟩ : Fin (n + 1)))) : ℝ) : Real.Angle))
        (by
          apply Continuous.measurable
          have hu := continuous_manuscriptPrefixVector n k (by omega)
          have hw : Continuous (fun eta : Fin k → Real.Angle ↦
              wedge (manuscriptPrefixVector n k (by omega) eta)
                (stdBasis (⟨k + 1, by omega⟩ : Fin (n + 1)))) := by
            unfold wedge
            exact (hu.matrix_vecMulVec continuous_const).sub
              (continuous_const.matrix_vecMulVec hu)
          have hi : Continuous (fun eta : Fin k → Real.Angle ↦
              hsInner A
                (wedge (manuscriptPrefixVector n k (by omega) eta)
                  (stdBasis (⟨k + 1, by omega⟩ : Fin (n + 1))))) := by
            unfold hsInner
            fun_prop
          exact continuous_quotient_mk'.comp
            (continuous_const.mul hi))

/-- The exact triangular angle shift used in the local coupling. -/
def localCouplingTriangular (n : ℕ) (A : Mat (n + 1)) (h : ℝ) :
    TriangularMap Real.Angle n :=
  localCouplingTriangularAux n A h n le_rfl

@[simp]
theorem finSnocEquiv_fst_apply_angle (k : ℕ)
    (theta : Fin (k + 1) → Real.Angle) (i : Fin k) :
    (finSnocEquiv Real.Angle k theta).1 i = theta i.castSucc := by
  simp only [finSnocEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply,
    Equiv.prodComm_apply]
  change (Fin.last k).removeNth theta i = theta i.castSucc
  rw [Fin.removeNth_last]
  rfl

@[simp]
theorem finSnocEquiv_snd_apply_angle (k : ℕ)
    (theta : Fin (k + 1) → Real.Angle) :
    (finSnocEquiv Real.Angle k theta).2 = theta (Fin.last k) := by
  rfl

theorem prefixAngles_finSnocEquiv_fst {r k : ℕ} (hr : r ≤ k)
    (theta : Fin (k + 1) → Real.Angle) :
    prefixAngles hr (finSnocEquiv Real.Angle k theta).1 =
      prefixAngles (hr.trans (Nat.le_succ k)) theta := by
  funext i
  rw [prefixAngles, prefixAngles, finSnocEquiv_fst_apply_angle]
  congr 1

/-- Formula for the first `k` coupled coordinates, using only the original
strict prefix of each coordinate. -/
def manuscriptCoupledAnglesPrefix (n : ℕ) (A : Mat (n + 1)) (h : ℝ)
    (k : ℕ) (hk : k ≤ n) (theta : Fin k → Real.Angle) :
    Fin k → Real.Angle :=
  fun i ↦ theta i +
    ((-h * hsInner A
      (wedge
        (manuscriptPrefixVector n i.val (by omega)
          (prefixAngles i.isLt.le theta))
        (stdBasis (⟨i.val + 1, by omega⟩ : Fin (n + 1)))) : ℝ) : Real.Angle)

theorem localCouplingTriangularAux_apply (n : ℕ) (A : Mat (n + 1))
    (h : ℝ) (k : ℕ) (hk : k ≤ n) (theta : Fin k → Real.Angle) :
    localCouplingTriangularAux n A h k hk theta =
      manuscriptCoupledAnglesPrefix n A h k hk theta := by
  induction k with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ k ih =>
      apply (finSnocEquiv Real.Angle k).injective
      simp only [localCouplingTriangularAux]
      rw [TriangularMap.finSnocEquiv_apply_snoc]
      apply Prod.ext
      · funext i
        rw [ih (by omega)]
        simp [manuscriptCoupledAnglesPrefix, prefixAngles,
          finSnocEquiv_fst_apply_angle]
        rw [prefixAngles_finSnocEquiv_fst]
      · simp [finSnocEquiv_snd_apply_angle,
          manuscriptCoupledAnglesPrefix, prefixAngles,
          finSnocEquiv_fst_apply_angle]
        rw [show (finSnocEquiv Real.Angle k theta).1 =
            prefixAngles (Nat.le_refl k) (finSnocEquiv Real.Angle k theta).1 by rfl,
          prefixAngles_finSnocEquiv_fst]

theorem localCouplingTriangular_apply (n : ℕ) (A : Mat (n + 1))
    (h : ℝ) (theta : Fin n → Real.Angle) :
    localCouplingTriangular n A h theta = manuscriptCoupledAngles n A h theta := by
  rw [localCouplingTriangular, localCouplingTriangularAux_apply]
  funext k
  rfl

theorem angleSweepFrame_eq_continuousSweepFrame (n : ℕ)
    (theta : Fin n → Real.Angle) (k : Fin n) :
    angleSweepFrame n theta k = continuousSweepFrame n theta k := by
  rw [continuousSweepFrame_eq_adjacentSweepFrame]
  unfold angleSweepFrame adjacentSweepFrame angleSweepPrefix
  rw [adjacentSweepPrefix_eq_take_finRange]

theorem coupledAngles_eq_manuscriptCoupledAngles (n : ℕ)
    (A : Mat (n + 1)) (h : ℝ) (theta : Fin n → Real.Angle) :
    coupledAngles n A h theta = manuscriptCoupledAngles n A h theta := by
  funext k
  rw [coupledAngles, manuscriptCoupledAngles, sweepProjectionCoefficient,
    angleSweepFrame_eq_continuousSweepFrame]

/-- Exact preservation of the independent uniform angle law by the local
coupling. -/
theorem measurePreserving_manuscriptCoupledAngles (n : ℕ)
    (A : Mat (n + 1)) (h : ℝ) :
    MeasurePreserving (manuscriptCoupledAngles n A h)
      (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))
      (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle)) := by
  have heq : manuscriptCoupledAngles n A h = localCouplingTriangular n A h := by
    funext theta
    exact (localCouplingTriangular_apply n A h theta).symm
  rw [heq]
  exact (localCouplingTriangular n A h).measurePreserving_haarAddCircle

/-- The concrete coupled angle vector used in the Taylor calculation has
exactly the independent product-uniform law. -/
theorem measurePreserving_coupledAngles (n : ℕ)
    (A : Mat (n + 1)) (h : ℝ) :
    MeasurePreserving (coupledAngles n A h)
      (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))
      (Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle)) := by
  have heq : coupledAngles n A h = manuscriptCoupledAngles n A h := by
    funext theta
    exact coupledAngles_eq_manuscriptCoupledAngles n A h theta
  rw [heq]
  exact measurePreserving_manuscriptCoupledAngles n A h

/-- The residual after orthogonal projection onto the sweep frame. -/
def sweepResidual (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) : Mat (n + 1) :=
  A - ∑ k, sweepProjectionCoefficient n A theta k • angleSweepFrame n theta k

/-- Exact Pythagoras identity for the infinitesimal residual. -/
theorem hsNormSq_sweepResidual (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) :
    hsNormSq (sweepResidual n A theta) =
      hsNormSq A - ∑ k, (sweepProjectionCoefficient n A theta k) ^ 2 := by
  let F : Fin n → Mat (n + 1) := angleSweepFrame n theta
  let a : Fin n → ℝ := sweepProjectionCoefficient n A theta
  have hAF (k : Fin n) : hsInner A (F k) = a k := rfl
  have hFA (k : Fin n) : hsInner (F k) A = a k := by
    rw [hsInner_comm, hAF]
  have hsumF (k : Fin n) :
      hsInner (F k) (∑ l, a l • F l) = a k := by
    rw [hsInner_sum_right]
    simp_rw [hsInner_smul_right]
    have horth (l : Fin n) :
        hsInner (F k) (F l) = if k = l then 1 else 0 := by
      exact hsInner_angleSweepFrame n theta k l
    simp_rw [horth]
    simp
  change hsNormSq (A - ∑ k, a k • F k) = hsNormSq A - ∑ k, (a k) ^ 2
  simp only [hsNormSq, sub_eq_add_neg, hsInner_add_left, hsInner_add_right]
  have hnegL (B C : Mat (n + 1)) : hsInner (-B) C = -hsInner B C := by
    rw [← neg_one_smul ℝ B, hsInner_smul_left]
    ring
  have hnegR (B C : Mat (n + 1)) : hsInner B (-C) = -hsInner B C := by
    rw [← neg_one_smul ℝ C, hsInner_smul_right]
    ring
  simp only [hnegL, hnegR]
  rw [hsInner_sum_right, hsInner_sum_left, hsInner_sum_left]
  simp_rw [hsInner_smul_right, hsInner_smul_left, hAF, hFA, hsumF]
  ring

/-- Conjugation by a permutation preserves the manuscript's skew-matrix
Hilbert--Schmidt norm. -/
@[simp]
theorem hsNormSq_permuteConjugate {N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (A : Mat N) :
    hsNormSq (permuteConjugate sigma A) = hsNormSq A := by
  let P : OrthogonalMatrix N := permutationOrthogonal N sigma
  have hF : frobeniusSq (permuteConjugate sigma A) = frobeniusSq A := by
    change frobeniusSq
      (P.1 * A * (Matrix.UnitaryGroup.transpose P).1) = frobeniusSq A
    rw [frobeniusSq_mul_right_orthogonal (P.1 * A)
        (Matrix.UnitaryGroup.transpose P),
      frobeniusSq_mul_left_orthogonal P A]
  rw [frobeniusSq_eq_two_mul_hsNormSq,
    frobeniusSq_eq_two_mul_hsNormSq] at hF
  linarith

/-- Mean squared infinitesimal residual over the continuous product-uniform
angle law. -/
def meanSweepResidualEnergy (n : ℕ) (A : Mat (n + 1)) : ℝ :=
  ∫ theta : Fin n → Real.Angle, hsNormSq (sweepResidual n A theta)
    ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))

theorem meanSweepResidualEnergy_eq (n : ℕ) (A : Mat (n + 1)) :
    meanSweepResidualEnergy n A = hsNormSq A - continuousFrameEnergy n A := by
  let mu : Measure (Fin n → Real.Angle) :=
    Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle)
  have hterm (k : Fin n) : Integrable
      (fun theta : Fin n → Real.Angle ↦
        (sweepProjectionCoefficient n A theta k) ^ 2) mu := by
    have hc : Continuous (fun theta : Fin n → Real.Angle ↦
        (sweepProjectionCoefficient n A theta k) ^ 2) := by
      have hframe := continuous_continuousSweepFrame n k
      have hi : Continuous (fun theta : Fin n → Real.Angle ↦
          hsInner A (continuousSweepFrame n theta k)) := by
        unfold hsInner
        exact continuous_const.mul
          ((continuous_const.matrix_mul hframe).matrix_trace)
      simp only [sweepProjectionCoefficient,
        angleSweepFrame_eq_continuousSweepFrame, pow_two]
      convert hi.mul hi using 1 <;> ext theta <;> rfl
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact
        (μ := mu) isCompact_univ hc.continuousOn)
  have hsum : Integrable (fun theta : Fin n → Real.Angle ↦
      ∑ k, (sweepProjectionCoefficient n A theta k) ^ 2) mu :=
    integrable_finsetSum Finset.univ (fun k _ ↦ hterm k)
  unfold meanSweepResidualEnergy
  change (∫ theta : Fin n → Real.Angle,
      hsNormSq (sweepResidual n A theta) ∂mu) = _
  calc
    (∫ theta : Fin n → Real.Angle,
        hsNormSq (sweepResidual n A theta) ∂mu) =
        ∫ theta : Fin n → Real.Angle,
          (hsNormSq A - ∑ k,
            (sweepProjectionCoefficient n A theta k) ^ 2) ∂mu := by
      apply integral_congr_ae
      filter_upwards with theta
      exact hsNormSq_sweepResidual n A theta
    _ = (∫ _theta : Fin n → Real.Angle, hsNormSq A ∂mu) -
        ∫ theta : Fin n → Real.Angle,
          ∑ k, (sweepProjectionCoefficient n A theta k) ^ 2 ∂mu := by
      exact integral_sub (integrable_const _) hsum
    _ = hsNormSq A - continuousFrameEnergy n A := by
      letI : IsProbabilityMeasure mu := by infer_instance
      rw [integral_const]
      simp
      unfold continuousFrameEnergy
      congr 2
      funext theta
      apply Finset.sum_congr rfl
      intro k _
      rw [sweepProjectionCoefficient,
        angleSweepFrame_eq_continuousSweepFrame]

/-- Exact fixed-parity mean-square contraction factor for the infinitesimal
coupling. -/
theorem expect_fixedParity_meanSweepResidualEnergy (n : ℕ) (hn : 1 ≤ n)
    (odd : Bool) (A : Mat (n + 1)) (hA : Aᵀ = -A)
    {r s : Fin (n + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup n,
      meanSweepResidualEnergy n
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      (1 - 2 / ((n + 1 : ℕ) : ℝ)) * hsNormSq A := by
  simp_rw [meanSweepResidualEnergy_eq,
    hsNormSq_permuteConjugate, Finset.expect_sub_distrib]
  rw [Fintype.expect_const,
    fixedParity_continuous_isotropy n hn odd A hA hrs]
  ring

/-- The preceding exact identity, explicitly expressed using the manuscript's
rate `r_(n+1) = sqrt (1 - 2/(n+1))`. -/
theorem expect_fixedParity_meanSweepResidualEnergy_contractionRate
    (n : ℕ) (hn : 2 ≤ n) (odd : Bool) (A : Mat (n + 1))
    (hA : Aᵀ = -A) {r s : Fin (n + 1)} (hrs : r ≠ s) :
    (𝔼 sigma : ContinuousParityGroup n,
      meanSweepResidualEnergy n
        (permuteConjugate (parityPermutation odd r s sigma) A)) =
      contractionRate (n + 1) ^ 2 * hsNormSq A := by
  rw [expect_fixedParity_meanSweepResidualEnergy n (by omega) odd A hA hrs,
    contractionRate_sq (by omega : 3 ≤ n + 1)]

/-- The recursively accumulated tangent is the sum of the corresponding
frame vectors. -/
theorem realSweepTangentPrefix_eq_listSum (n : ℕ) (x v : Fin n → ℝ)
    (k : ℕ) (hk : k ≤ n) :
    realSweepTangentPrefix n x v k =
      (((List.finRange n).take k).map
        (fun i ↦ v i • sweepFrame n x i)).sum := by
  induction k with
  | zero => simp [realSweepTangentPrefix]
  | succ k ih =>
      have hkn : k < n := by omega
      rw [realSweepTangentPrefix_succ n x v k hkn, ih (by omega)]
      rw [← List.take_append_getElem (l := List.finRange n) (i := k) (by simpa)]
      simp

theorem realSweepTangentPrefix_full_eq_sum (n : ℕ) (x v : Fin n → ℝ) :
    realSweepTangentPrefix n x v n = ∑ k, v k • sweepFrame n x k := by
  rw [realSweepTangentPrefix_eq_listSum n x v n le_rfl]
  have htake : (List.finRange n).take n = List.finRange n := by simp
  rw [htake]
  rw [← List.sum_toFinset _ (List.nodup_finRange n), List.toFinset_finRange]

/-- The real velocity used to realize `coupledAngles` along a line. -/
def couplingAngleVelocity (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) (k : Fin n) : ℝ :=
  -sweepProjectionCoefficient n A theta k

theorem coupledAngles_eq_sweepLine (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) (h : ℝ) :
    coupledAngles n A h theta = fun k ↦
      ((sweepLine (fun i ↦ (theta i).toReal)
        (couplingAngleVelocity n A theta) h k : ℝ) : Real.Angle) := by
  funext k
  simp only [coupledAngles, sweepLine, couplingAngleVelocity]
  change theta k + ((-h * sweepProjectionCoefficient n A theta k : ℝ) : Real.Angle) =
    (((theta k).toReal + h * -sweepProjectionCoefficient n A theta k : ℝ) :
      Real.Angle)
  rw [Real.Angle.coe_add, Real.Angle.coe_toReal]
  congr 1
  ring

theorem adjacentSweep_coupledAngles_eq_sweepMatrixLine (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) (h : ℝ) :
    (adjacentSweep n (coupledAngles n A h theta)).1 =
      sweepMatrixLine n (fun i ↦ (theta i).toReal)
        (couplingAngleVelocity n A theta) h := by
  rw [sweepMatrixLine, realSweepPrefix_full, coupledAngles_eq_sweepLine]

/-- The shifted sweep has velocity equal to the negative orthogonal projection
onto the sweep frame. -/
theorem hasDerivAt_adjacentSweep_coupledAngles (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) :
    HasDerivAt
      (fun h : ℝ ↦ (adjacentSweep n (coupledAngles n A h theta)).1)
      ((adjacentSweep n theta).1 *
        (-(∑ k, sweepProjectionCoefficient n A theta k •
          angleSweepFrame n theta k))) 0 := by
  let x : Fin n → ℝ := fun i ↦ (theta i).toReal
  let v : Fin n → ℝ := couplingAngleVelocity n A theta
  have hline := hasDerivAt_sweepMatrixLine_matrix n x v 0
  have hline' : HasDerivAt
      (fun h : ℝ ↦ (adjacentSweep n (coupledAngles n A h theta)).1)
      (sweepMatrixLineDeriv n x v 0) 0 := by
    apply hline.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun h ↦
      by simpa [x, v] using
        (adjacentSweep_coupledAngles_eq_sweepMatrixLine n A theta h)
  apply hline'.congr_deriv
  simp only [sweepMatrixLineDeriv]
  have hzero : sweepLine x v 0 = x := by
    funext i
    simp [sweepLine]
  rw [hzero, realSweepTangentPrefix_full_eq_sum]
  rw [realSweepPrefix_full]
  have htheta : (fun i ↦ ((x i : ℝ) : Real.Angle)) = theta := by
    funext i
    simpa [x] using Real.Angle.coe_toReal (theta i)
  rw [htheta]
  simp only [x]
  simp_rw [← angleSweepFrame_eq_sweepFrame n theta]
  simp only [v, couplingAngleVelocity]
  rw [← Finset.sum_neg_distrib]
  simp only [neg_smul]

/-- The velocity of the shifted sweep, written without choosing discontinuous
real representatives of its circle-valued angles. -/
def shiftedSweepVelocity (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) (h : ℝ) : Mat (n + 1) :=
  (adjacentSweep n (coupledAngles n A h theta)).1 *
    (∑ k, couplingAngleVelocity n A theta k •
      angleSweepFrame n (coupledAngles n A h theta) k)

/-- Derivative of the shifted sweep at an arbitrary value of the displacement
parameter. -/
theorem hasDerivAt_adjacentSweep_coupledAngles_at (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) (t : ℝ) :
    HasDerivAt
      (fun h : ℝ ↦ (adjacentSweep n (coupledAngles n A h theta)).1)
      (shiftedSweepVelocity n A theta t) t := by
  let x : Fin n → ℝ := fun i ↦ (theta i).toReal
  let v : Fin n → ℝ := couplingAngleVelocity n A theta
  have hline := hasDerivAt_sweepMatrixLine_matrix n x v t
  have hline' : HasDerivAt
      (fun h : ℝ ↦ (adjacentSweep n (coupledAngles n A h theta)).1)
      (sweepMatrixLineDeriv n x v t) t := by
    apply hline.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun h ↦ by
      simpa [x, v] using
        (adjacentSweep_coupledAngles_eq_sweepMatrixLine n A theta h)
  apply hline'.congr_deriv
  simp only [shiftedSweepVelocity, sweepMatrixLineDeriv]
  rw [realSweepTangentPrefix_full_eq_sum, realSweepPrefix_full]
  have hangles : (fun i ↦ ((sweepLine x v t i : ℝ) : Real.Angle)) =
      coupledAngles n A t theta := by
    exact (coupledAngles_eq_sweepLine n A theta t).symm
  rw [hangles]
  have hframe (k : Fin n) : sweepFrame n (sweepLine x v t) k =
      angleSweepFrame n (coupledAngles n A t theta) k := by
    rw [← conjugatedGenerator_realSweepPrefix]
    unfold angleSweepFrame
    congr 1
    have hpref : realSweepPrefix n (sweepLine x v t) k.val =
        angleSweepPrefix n (coupledAngles n A t theta) k.val := by
      unfold realSweepPrefix angleSweepPrefix
      exact congrArg
        (fun eta : Fin n → Real.Angle ↦
          ((List.finRange n).take k.val).foldl
            (fun Q i ↦ adjacentRotation i (eta i) * Q) 1)
        hangles
    exact congrArg Subtype.val hpref
  simp_rw [hframe]
  rfl

/-- For finite real matrices, entrywise continuity implies continuity for the
Frobenius norm topology selected in this file. -/
theorem continuous_matrix_frobenius_of_apply {X : Type*} [TopologicalSpace X]
    {N : ℕ} {f : X → Mat N}
    (hf : ∀ i j, Continuous (fun x ↦ f x i j)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Continuous (fun y ↦
      ∑ i : Fin N, ∑ j : Fin N, ‖f y i j - f x i j‖ ^ (2 : ℝ)) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (Real.continuous_rpow_const (by norm_num)).comp
      ((hf i j).sub continuous_const).norm
  have hrpow := (Real.continuous_rpow_const
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).comp hsum
  have ht : ContinuousAt
      (fun y ↦ (∑ i : Fin N, ∑ j : Fin N,
        ‖f y i j - f x i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) x := by
    convert hrpow.continuousAt using 1 <;> rfl
  simp only [Matrix.frobenius_norm_def, Matrix.sub_apply]
  convert ht.tendsto using 1 <;>
    simp only [Function.comp_apply, sub_self, norm_zero,
      Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), Finset.sum_const_zero]

theorem continuous_sweepProjectionCoefficient_joint (n : ℕ) (k : Fin n) :
    Continuous (fun p : Mat (n + 1) × (Fin n → Real.Angle) ↦
      sweepProjectionCoefficient n p.1 p.2 k) := by
  have hframe : Continuous (fun p : Mat (n + 1) × (Fin n → Real.Angle) ↦
      angleSweepFrame n p.2 k) := by
    apply continuous_matrix_frobenius_of_apply
    intro i j
    simpa only [angleSweepFrame_eq_continuousSweepFrame, Function.comp_apply] using
      (((continuous_continuousSweepFrame n k).comp continuous_snd).matrix_elem i j)
  rw [show (fun p : Mat (n + 1) × (Fin n → Real.Angle) ↦
      sweepProjectionCoefficient n p.1 p.2 k) =
    fun p ↦ (1 / 2 : ℝ) * ∑ i, ∑ j,
      p.1 i j * angleSweepFrame n p.2 k i j by
      funext p
      exact hsInner_eq_sum _ _]
  fun_prop

theorem continuous_angleSweepFrame_frobenius (n : ℕ) (k : Fin n) :
    Continuous (fun theta : Fin n → Real.Angle ↦ angleSweepFrame n theta k) := by
  apply continuous_matrix_frobenius_of_apply
  intro i j
  simpa only [angleSweepFrame_eq_continuousSweepFrame] using
    (continuous_continuousSweepFrame n k).matrix_elem i j

theorem continuous_adjacentSweep_coe_frobenius (n : ℕ) :
    Continuous (fun theta : Fin n → Real.Angle ↦ (adjacentSweep n theta).1) := by
  apply continuous_matrix_frobenius_of_apply
  intro i j
  exact ((continuous_adjacentSweep n).subtype_val.matrix_elem i j)

theorem isometry_matrix_transpose_frobenius (N : ℕ) :
    Isometry (Matrix.transpose : Mat N → Mat N) := by
  rw [isometry_iff_dist_eq]
  intro A B
  simp only [dist_eq_norm, ← Matrix.transpose_sub, Matrix.frobenius_norm_transpose]

/-- The inverse-function-theorem logarithm, instantiated directly in the
Frobenius matrix Banach algebra. -/
def frobeniusOrthogonalLocalLog {N : ℕ} (V : OrthogonalMatrix N) : Mat N :=
  (localExpInverse : Mat N → Mat N) V.1

theorem hasStrictFDerivAt_frobeniusLocalExpInverse (N : ℕ) :
    HasStrictFDerivAt (localExpInverse : Mat N → Mat N)
      ((ContinuousLinearEquiv.refl ℝ (Mat N)) : Mat N →L[ℝ] Mat N) 1 := by
  simpa [localExpInverse, frobeniusMatrixAddCommGroup, frobeniusMatrixModule,
    frobeniusMatrixTopologicalSpace] using
    (localExpStrict (A := Mat N)).to_localInverse

/-- Joint continuity of the triangular angle shift in the skew matrix, base
angles, and displacement parameter. -/
theorem continuous_coupledAngles_joint (n : ℕ) :
    Continuous (fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      coupledAngles n p.1.1 p.2 p.1.2) := by
  apply continuous_pi
  intro k
  have htheta : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦ p.1.2 k) :=
    (continuous_apply k).comp continuous_fst.snd
  have hframe : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      angleSweepFrame n p.1.2 k) := by
    apply continuous_matrix_frobenius_of_apply
    intro i j
    simpa only [angleSweepFrame_eq_continuousSweepFrame, Function.comp_apply] using
      (((continuous_continuousSweepFrame n k).comp continuous_fst.snd).matrix_elem i j)
  have hinner : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      sweepProjectionCoefficient n p.1.1 p.1.2 k) := by
    exact (continuous_sweepProjectionCoefficient_joint n k).comp continuous_fst
  unfold coupledAngles
  exact htheta.add (continuous_quotient_mk'.comp (continuous_snd.neg.mul hinner))

theorem continuous_shiftedSweepVelocity_joint (n : ℕ) :
    Continuous (fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      shiftedSweepVelocity n p.1.1 p.1.2 p.2) := by
  let cpl := fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
    coupledAngles n p.1.1 p.2 p.1.2
  have hcpl : Continuous cpl := continuous_coupledAngles_joint n
  have hQ : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n (cpl p)).1) :=
    (continuous_adjacentSweep_coe_frobenius n).comp hcpl
  have hsum : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      ∑ k, couplingAngleVelocity n p.1.1 p.1.2 k •
        angleSweepFrame n (cpl p) k) := by
    apply continuous_finsetSum
    intro k _
    have hv : Continuous (fun p :
        (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
        couplingAngleVelocity n p.1.1 p.1.2 k) := by
      exact ((continuous_sweepProjectionCoefficient_joint n k).comp
        continuous_fst).neg
    exact hv.smul ((continuous_angleSweepFrame_frobenius n k).comp hcpl)
  unfold shiftedSweepVelocity
  exact hQ.mul hsum

/-- The relative output matrix in the local coupling. -/
def localRelativeOutput (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) (h : ℝ) : Mat (n + 1) :=
  (adjacentSweep n theta).1ᵀ *
    (adjacentSweep n (coupledAngles n A h theta)).1 * exp (h • A)

/-- The derivative of `localRelativeOutput` at an arbitrary displacement. -/
def localRelativeOutputDeriv (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) (h : ℝ) : Mat (n + 1) :=
  (adjacentSweep n theta).1ᵀ * shiftedSweepVelocity n A theta h * exp (h • A) +
    ((adjacentSweep n theta).1ᵀ *
      (adjacentSweep n (coupledAngles n A h theta)).1) *
      (exp (h • A) * A)

/-- Joint continuity of the derivative supplies the compact-uniform Taylor
control used below. -/
theorem continuous_localRelativeOutputDeriv_joint (n : ℕ) :
    Continuous (fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      localRelativeOutputDeriv n p.1.1 p.1.2 p.2) := by
  let cpl := fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
    coupledAngles n p.1.1 p.2 p.1.2
  have hcpl : Continuous cpl := continuous_coupledAngles_joint n
  have hQ₀ : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n p.1.2).1) :=
    (continuous_adjacentSweep_coe_frobenius n).comp continuous_fst.snd
  have hQ₁ : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n (cpl p)).1) :=
    (continuous_adjacentSweep_coe_frobenius n).comp hcpl
  have hV : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      shiftedSweepVelocity n p.1.1 p.1.2 p.2) :=
    continuous_shiftedSweepVelocity_joint n
  have hExp : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      exp (p.2 • p.1.1)) :=
    NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst.fst)
  have hQ₀T : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n p.1.2).1ᵀ) :=
    (isometry_matrix_transpose_frobenius (n + 1)).continuous.comp hQ₀
  unfold localRelativeOutputDeriv
  exact ((hQ₀T.mul hV).mul hExp).add
    ((hQ₀T.mul hQ₁).mul (hExp.mul continuous_fst.fst))

theorem continuous_localRelativeOutput_joint (n : ℕ) :
    Continuous (fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      localRelativeOutput n p.1.1 p.1.2 p.2) := by
  let cpl := fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
    coupledAngles n p.1.1 p.2 p.1.2
  have hcpl : Continuous cpl := continuous_coupledAngles_joint n
  have hQ₀ : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n p.1.2).1) :=
    (continuous_adjacentSweep_coe_frobenius n).comp continuous_fst.snd
  have hQ₁ : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n (cpl p)).1) :=
    (continuous_adjacentSweep_coe_frobenius n).comp hcpl
  have hExp : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      exp (p.2 • p.1.1)) :=
    NormedSpace.exp_continuous.comp (continuous_snd.smul continuous_fst.fst)
  have hQ₀T : Continuous (fun p :
      (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
      (adjacentSweep n p.1.2).1ᵀ) :=
    (isometry_matrix_transpose_frobenius (n + 1)).continuous.comp hQ₀
  unfold localRelativeOutput
  exact (hQ₀T.mul hQ₁).mul hExp

theorem hasDerivAt_localRelativeOutput_at (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) (t : ℝ) :
    HasDerivAt (localRelativeOutput n A theta)
      (localRelativeOutputDeriv n A theta t) t := by
  have hshift := hasDerivAt_adjacentSweep_coupledAngles_at n A theta t
  have hleft := hshift.const_mul (adjacentSweep n theta).1ᵀ
  have hexp := hasDerivAt_exp_smul_const A t
  have hprod := hleft.mul hexp
  exact hprod.congr_deriv (by simp only [localRelativeOutputDeriv])

@[simp]
theorem localRelativeOutput_zero (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) :
    localRelativeOutput n A theta 0 = 1 := by
  have hc : coupledAngles n A 0 theta = theta := by
    funext k
    simp [coupledAngles]
  rw [localRelativeOutput, hc]
  simp only [zero_smul, exp_zero, mul_one]
  exact (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp
    (adjacentSweep n theta).2

/-- First-order relative-output expansion from the local coupling. -/
theorem hasDerivAt_localRelativeOutput_zero (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) :
    HasDerivAt (localRelativeOutput n A theta) (sweepResidual n A theta) 0 := by
  let Q : Mat (n + 1) := (adjacentSweep n theta).1
  let S : Mat (n + 1) :=
    ∑ k, sweepProjectionCoefficient n A theta k • angleSweepFrame n theta k
  have hshift := hasDerivAt_adjacentSweep_coupledAngles n A theta
  have hleft := hshift.const_mul Qᵀ
  have hexp := hasDerivAt_exp_smul_const A (0 : ℝ)
  have hprod := hleft.mul hexp
  have hQQ : Qᵀ * Q = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin (n + 1)) ℝ).mp
      (adjacentSweep n theta).2
  have hc : coupledAngles n A 0 theta = theta := by
    funext k
    simp [coupledAngles]
  have hderiv :
      (Qᵀ * (Q * (-S))) * exp ((0 : ℝ) • A) +
          (Qᵀ * (adjacentSweep n (coupledAngles n A 0 theta)).1) *
            (exp ((0 : ℝ) • A) * A) = A - S := by
    rw [hc]
    simp only [zero_smul, exp_zero, one_mul, mul_one]
    rw [← Matrix.mul_assoc Qᵀ Q, hQQ]
    simp only [one_mul]
    change -S + A = A + -S
    exact add_comm _ _
  apply hprod.congr_deriv
  simpa [localRelativeOutput, sweepResidual, Q, S, sub_eq_add_neg, add_comm] using hderiv

@[simp]
theorem localRelativeOutputDeriv_zero (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) :
    localRelativeOutputDeriv n A theta 0 = sweepResidual n A theta := by
  exact (hasDerivAt_localRelativeOutput_at n A theta 0).unique
    (hasDerivAt_localRelativeOutput_zero n A theta)

/-- The first-order remainder is little-o of `h`, uniformly when the matrix
and angle parameters range over an arbitrary compact set.  This is the
precise compact-uniform Taylor statement used in the manuscript. -/
theorem localRelativeOutput_uniform_taylor_on_compact (n : ℕ)
    (K : Set (Mat (n + 1) × (Fin n → Real.Angle))) (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : Mat (n + 1))
      (theta : Fin n → Real.Angle), (A, theta) ∈ K →
      ∀ h : ℝ, |h| < δ →
        ‖localRelativeOutput n A theta h - 1 -
          h • sweepResidual n A theta‖ ≤ ε * |h| := by
  intro ε hε
  let G := fun p : (Mat (n + 1) × (Fin n → Real.Angle)) × ℝ ↦
    localRelativeOutputDeriv n p.1.1 p.1.2 p.2
  let S : Set ((Mat (n + 1) × (Fin n → Real.Angle)) × ℝ) :=
    K ×ˢ Set.Icc (-1) 1
  have hS : IsCompact S := hK.prod isCompact_Icc
  have huc : UniformContinuousOn G S :=
    hS.uniformContinuousOn_of_continuous
      (continuous_localRelativeOutputDeriv_joint n).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨d, hd, hmod⟩ := huc ε hε
  refine ⟨min d 1, lt_min hd zero_lt_one, ?_⟩
  intro A theta hparam h hh
  let D₀ : Mat (n + 1) := localRelativeOutputDeriv n A theta 0
  let R : ℝ → Mat (n + 1) := fun t ↦
    localRelativeOutput n A theta t - t • D₀
  have habs : |h| < 1 := lt_of_lt_of_le hh (min_le_right d 1)
  have hh_d : |h| < d := lt_of_lt_of_le hh (min_le_left d 1)
  have hder (t : ℝ) : HasDerivAt R
      (localRelativeOutputDeriv n A theta t - D₀) t := by
    have hsmul : HasDerivAt (fun u : ℝ ↦ u • D₀) D₀ t := by
      simpa only [frobeniusMatrixAddCommGroup, frobeniusMatrixModule,
        frobeniusMatrixTopologicalSpace, id_eq, one_smul] using
        (hasDerivAt_id t).smul_const D₀
    exact (hasDerivAt_localRelativeOutput_at n A theta t).sub hsmul
  have hbound (t : ℝ) (ht : t ∈ Set.uIcc 0 h) :
      ‖localRelativeOutputDeriv n A theta t - D₀‖ ≤ ε := by
    have ht_le : |t| ≤ |h| := by
      simpa only [sub_zero] using Set.abs_sub_left_of_mem_uIcc ht
    have ht_one : |t| < 1 := lt_of_le_of_lt ht_le habs
    have ht_d : |t| < d := lt_of_le_of_lt ht_le hh_d
    have htI : t ∈ Set.Icc (-1 : ℝ) 1 := by
      exact ⟨(abs_lt.mp ht_one).1.le, (abs_lt.mp ht_one).2.le⟩
    have hzI : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    have hout := hmod ((A, theta), t) ⟨hparam, htI⟩
      ((A, theta), 0) ⟨hparam, hzI⟩ (by
        rw [dist_prod_same_left, Real.dist_eq]
        simpa only [sub_zero] using ht_d)
    exact le_of_lt (by
      simpa only [G, D₀, dist_eq_norm] using hout)
  have hmv := (convex_uIcc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hder t).hasDerivWithinAt)
    hbound (Set.left_mem_uIcc) (Set.right_mem_uIcc)
  have hnorm : ‖R h - R 0‖ =
      ‖localRelativeOutput n A theta h - 1 -
        h • sweepResidual n A theta‖ := by
    simp only [R, D₀, localRelativeOutput_zero,
      localRelativeOutputDeriv_zero, zero_smul, sub_zero]
    congr 1
    abel
  rw [← hnorm]
  calc
    ‖R h - R 0‖ ≤ ε * ‖h - 0‖ := hmv
    _ = ε * |h| := by rw [sub_zero, Real.norm_eq_abs]

/-- In the Frobenius norm, `hsNormSq` is one half of the squared norm. -/
theorem hsNormSq_eq_half_norm_sq {N : ℕ} (B : Mat N) :
    hsNormSq B = (1 / 2 : ℝ) * ‖B‖ ^ 2 := by
  have h := frobeniusSq_eq_two_mul_hsNormSq B
  rw [← frobenius_norm_sq] at h
  linarith

theorem hsNormSq_sweepResidual_le (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) :
    hsNormSq (sweepResidual n A theta) ≤ hsNormSq A := by
  rw [hsNormSq_sweepResidual]
  exact sub_le_self _ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_sweepResidual_le (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) :
    ‖sweepResidual n A theta‖ ≤ ‖A‖ := by
  have hsq := hsNormSq_sweepResidual_le n A theta
  rw [hsNormSq_eq_half_norm_sq, hsNormSq_eq_half_norm_sq] at hsq
  nlinarith [norm_nonneg (sweepResidual n A theta), norm_nonneg A]

/-- A quantitative consequence of a first-order remainder bound.  Its leading
term is the exact squared residual; all loss is displayed explicitly. -/
theorem hsNormSq_localRelativeOutput_sub_one_le (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) (h ε : ℝ)
    (hA : hsNormSq A = 1) (hε : 0 ≤ ε)
    (hrem : ‖localRelativeOutput n A theta h - 1 -
      h • sweepResidual n A theta‖ ≤ ε * |h|) :
    hsNormSq (localRelativeOutput n A theta h - 1) ≤
      h ^ 2 * hsNormSq (sweepResidual n A theta) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
  let R := sweepResidual n A theta
  let E := localRelativeOutput n A theta h - 1 - h • R
  have hnormA : ‖A‖ = Real.sqrt 2 := by
    rw [hsNormSq_eq_half_norm_sq] at hA
    apply (sq_eq_sq₀ (norm_nonneg A) (Real.sqrt_nonneg 2)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hR : ‖R‖ ≤ Real.sqrt 2 := by
    rw [← hnormA]
    exact norm_sweepResidual_le n A theta
  have hdecomp : localRelativeOutput n A theta h - 1 = h • R + E := by
    dsimp only [E]
    abel
  have htri : ‖localRelativeOutput n A theta h - 1‖ ≤
      |h| * ‖R‖ + ε * |h| := by
    rw [hdecomp]
    calc
      ‖h • R + E‖ ≤ ‖h • R‖ + ‖E‖ := norm_add_le _ _
      _ ≤ |h| * ‖R‖ + ε * |h| := by
        rw [norm_smul, Real.norm_eq_abs]
        have hE : ‖E‖ ≤ ε * |h| := by simpa only [E, R] using hrem
        linarith
  have hsq : ‖localRelativeOutput n A theta h - 1‖ ^ 2 ≤
      (|h| * ‖R‖ + ε * |h|) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg
      (mul_nonneg (abs_nonneg h) (norm_nonneg R))
      (mul_nonneg hε (abs_nonneg h)))).mpr htri
  rw [hsNormSq_eq_half_norm_sq, hsNormSq_eq_half_norm_sq]
  change (1 / 2 : ℝ) * ‖localRelativeOutput n A theta h - 1‖ ^ 2 ≤
    h ^ 2 * ((1 / 2 : ℝ) * ‖R‖ ^ 2) +
      (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2
  calc
    (1 / 2 : ℝ) * ‖localRelativeOutput n A theta h - 1‖ ^ 2 ≤
        (1 / 2 : ℝ) * (|h| * ‖R‖ + ε * |h|) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = h ^ 2 * ((1 / 2 : ℝ) * ‖R‖ ^ 2) +
        (‖R‖ * ε + ε ^ 2 / 2) * h ^ 2 := by
      rw [← sq_abs h]
      ring
    _ ≤ h ^ 2 * ((1 / 2 : ℝ) * ‖R‖ ^ 2) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
      have hre : ‖R‖ * ε ≤ Real.sqrt 2 * ε :=
        mul_le_mul_of_nonneg_right hR hε
      gcongr

/-- Compact-uniform Taylor control on the full unit Hilbert--Schmidt sphere
and on the whole angle torus.  In particular, the constants are independent
of the normalized tangent matrix and of the sampled angles. -/
theorem localRelativeOutput_uniform_taylor_unit (n : ℕ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : Mat (n + 1)), hsNormSq A = 1 →
      ∀ (theta : Fin n → Real.Angle) (h : ℝ), |h| < δ →
        ‖localRelativeOutput n A theta h - 1 -
          h • sweepResidual n A theta‖ ≤ ε * |h| := by
  let K : Set (Mat (n + 1) × (Fin n → Real.Angle)) :=
    Metric.sphere (0 : Mat (n + 1)) (Real.sqrt 2) ×ˢ Set.univ
  have hK : IsCompact K := (isCompact_sphere (0 : Mat (n + 1))
    (Real.sqrt 2)).prod isCompact_univ
  intro ε hε
  obtain ⟨δ, hδ, hrem⟩ :=
    localRelativeOutput_uniform_taylor_on_compact n K hK ε hε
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

theorem continuous_hsNormSq_frobenius {N : ℕ} :
    Continuous (hsNormSq : Mat N → ℝ) := by
  have heq : (hsNormSq : Mat N → ℝ) =
      fun B ↦ (1 / 2 : ℝ) * ‖B‖ ^ 2 := by
    funext B
    exact hsNormSq_eq_half_norm_sq B
  rw [heq]
  fun_prop

/-- Uniformly in the matrix entries, the coupled relative output has the
claimed first-order expansion at each fixed angle vector. -/
theorem localRelativeOutput_isLittleO (n : ℕ) (A : Mat (n + 1))
    (theta : Fin n → Real.Angle) :
    (fun h : ℝ ↦ localRelativeOutput n A theta h - 1 -
      h • sweepResidual n A theta) =o[nhds 0] (fun h : ℝ ↦ h) := by
  have h := (hasDerivAt_localRelativeOutput_zero n A theta).isLittleO
  simpa only [localRelativeOutput_zero, sub_zero] using h

/-- Squared infinitesimal output displacement converges to the squared norm
of the projected residual.  This is the rigorous pointwise Taylor statement
underlying the one-step contraction. -/
theorem tendsto_hsNormSq_localRelativeOutput_slope (n : ℕ)
    (A : Mat (n + 1)) (theta : Fin n → Real.Angle) :
    Tendsto
      (fun h : ℝ ↦ hsNormSq
        (h⁻¹ • (localRelativeOutput n A theta h - 1)))
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (nhds (hsNormSq (sweepResidual n A theta))) := by
  have hslope := (hasDerivAt_localRelativeOutput_zero n A theta).tendsto_slope_zero
  have hcomp := (continuous_hsNormSq_frobenius (N := n + 1)).continuousAt.tendsto.comp hslope
  simpa only [Function.comp_def, zero_add, localRelativeOutput_zero] using hcomp

/-! ## A Frobenius local logarithm on the orthogonal group -/

theorem continuous_orthogonal_coe_frobenius (N : ℕ) :
    Continuous (fun V : OrthogonalMatrix N ↦ V.1) := by
  apply continuous_matrix_frobenius_of_apply
  intro i j
  exact continuous_subtype_val.matrix_elem i j

theorem frobeniusOrthogonalLocalLog_tendsto (N : ℕ) :
    Tendsto (frobeniusOrthogonalLocalLog : OrthogonalMatrix N → Mat N)
      (nhds 1) (nhds 0) := by
  have hcoe : Tendsto (fun V : OrthogonalMatrix N ↦ V.1)
      (nhds 1) (nhds 1) := by
    simpa using (continuous_orthogonal_coe_frobenius N).tendsto
      (1 : OrthogonalMatrix N)
  exact (localExpInverse_tendsto (A := Mat N)).comp hcoe

theorem eventually_exp_frobeniusOrthogonalLocalLog (N : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix N),
      NormedSpace.exp (frobeniusOrthogonalLocalLog V) = V.1 := by
  have hcoe : Tendsto (fun V : OrthogonalMatrix N ↦ V.1)
      (nhds 1) (nhds 1) := by
    simpa using (continuous_orthogonal_coe_frobenius N).tendsto
      (1 : OrthogonalMatrix N)
  exact hcoe.eventually (eventually_exp_localExpInverse (A := Mat N))

theorem frobeniusOrthogonalLocalLog_skew_of_leftInverse {N : ℕ}
    (V : OrthogonalMatrix N)
    (hexp : NormedSpace.exp (frobeniusOrthogonalLocalLog V) = V.1)
    (hleft : (localExpInverse : Mat N → Mat N)
      (NormedSpace.exp (-(frobeniusOrthogonalLocalLog V).transpose)) =
        -(frobeniusOrthogonalLocalLog V).transpose) :
    (frobeniusOrthogonalLocalLog V).transpose =
      -frobeniusOrthogonalLocalLog V := by
  let L := frobeniusOrthogonalLocalLog V
  let T : Mat N := V.1
  have hunit : T.transpose * T = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp V.2
  have hexpTranspose : NormedSpace.exp (-L.transpose) = T := by
    calc
      NormedSpace.exp (-L.transpose) = NormedSpace.exp (-L.transpose) * 1 := by simp
      _ = NormedSpace.exp (-L.transpose) * (T.transpose * T) := by rw [hunit]
      _ = (NormedSpace.exp (-L.transpose) * T.transpose) * T := by
        rw [mul_assoc]
      _ = (NormedSpace.exp (-L.transpose) *
          (NormedSpace.exp L).transpose) * T := by rw [hexp]
      _ = (NormedSpace.exp (-L.transpose) *
          NormedSpace.exp L.transpose) * T := by
        congr 2
        exact (Matrix.exp_transpose L).symm
      _ = NormedSpace.exp ((-L.transpose) + L.transpose) * T := by
        rw [localExp_add_of_commute ((Commute.refl L.transpose).neg_left)]
      _ = T := by simp
  have hlog : L = -L.transpose := by
    calc
      L = (localExpInverse : Mat N → Mat N) T := rfl
      _ = (localExpInverse : Mat N → Mat N)
          (NormedSpace.exp (-L.transpose)) := by rw [hexpTranspose]
      _ = -L.transpose := hleft
  calc
    L.transpose = -(-L.transpose) := by simp
    _ = -L := by rw [← hlog]

theorem eventually_frobeniusOrthogonalLocalLog_skew (N : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix N),
      (frobeniusOrthogonalLocalLog V).transpose =
        -frobeniusOrthogonalLocalLog V := by
  have hnegTransposeAtZero : Tendsto (fun L : Mat N ↦ -L.transpose)
      (nhds 0) (nhds 0) := by
    have ht : Continuous (fun L : Mat N ↦ L.transpose) :=
      isometry_matrix_transpose_frobenius N |>.continuous
    have hneg : Continuous (fun L : Mat N ↦ -L.transpose) := ht.neg
    simpa using hneg.tendsto (0 : Mat N)
  have hnegTranspose : Tendsto
      (fun V : OrthogonalMatrix N ↦
        -(frobeniusOrthogonalLocalLog V).transpose)
      (nhds 1) (nhds 0) :=
    hnegTransposeAtZero.comp (frobeniusOrthogonalLocalLog_tendsto N)
  have hleft : ∀ᶠ V in nhds (1 : OrthogonalMatrix N),
      (localExpInverse : Mat N → Mat N)
        (NormedSpace.exp (-(frobeniusOrthogonalLocalLog V).transpose)) =
          -(frobeniusOrthogonalLocalLog V).transpose :=
    hnegTranspose.eventually (eventually_localExpInverse_exp (A := Mat N))
  filter_upwards [eventually_exp_frobeniusOrthogonalLocalLog N, hleft]
    with V hVexp hVleft
  exact frobeniusOrthogonalLocalLog_skew_of_leftInverse V hVexp hVleft

theorem eventually_skewIntrinsicNNDist_one_le_frobeniusLocalLog (N : ℕ) :
    ∀ᶠ V in nhds (1 : OrthogonalMatrix N),
      (skewIntrinsicNNDist 1 V : ℝ) ≤
        hsNorm (frobeniusOrthogonalLocalLog V) := by
  filter_upwards [eventually_exp_frobeniusOrthogonalLocalLog N,
    eventually_frobeniusOrthogonalLocalLog_skew N] with V hVexp hVskew
  let B : SkewMatrix N := ⟨frobeniusOrthogonalLocalLog V, hVskew⟩
  have hB : skewExp B = V := by
    apply Subtype.ext
    exact hVexp
  have hdist := skewIntrinsicNNDist_skewExp_mul_le B
    (1 : OrthogonalMatrix N)
  have hdist' : skewIntrinsicNNDist 1 V ≤
      ⟨hsNorm (frobeniusOrthogonalLocalLog V), hsNorm_nonneg _⟩ := by
    simpa [hB, B] using hdist
  exact_mod_cast hdist'

def smulSkewMatrix {N : ℕ} (h : ℝ) (A : SkewMatrix N) : SkewMatrix N :=
  ⟨h • A.1, by simp [A.2]⟩

@[simp] theorem smulSkewMatrix_coe {N : ℕ} (h : ℝ) (A : SkewMatrix N) :
    (smulSkewMatrix h A).1 = h • A.1 := rfl

/-- The relative position of the two coupled outputs, as an actual point of
the orthogonal group. -/
def localRelativeOrthogonal (n : ℕ) (A : SkewMatrix (n + 1))
    (theta : Fin n → Real.Angle) (h : ℝ) : OrthogonalMatrix (n + 1) :=
  (adjacentSweep n theta)⁻¹ *
    adjacentSweep n (coupledAngles n A.1 h theta) * skewExp (smulSkewMatrix h A)

@[simp] theorem localRelativeOrthogonal_coe (n : ℕ)
    (A : SkewMatrix (n + 1)) (theta : Fin n → Real.Angle) (h : ℝ) :
    (localRelativeOrthogonal n A theta h).1 =
      localRelativeOutput n A.1 theta h := by
  simp [localRelativeOrthogonal, localRelativeOutput, smulSkewMatrix,
    Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rfl

/-- The Frobenius local logarithm has derivative the identity at the identity
matrix.  This epsilon form is convenient for uniform composition estimates. -/
theorem eventually_frobeniusLocalExpInverse_linear_error (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : Mat N in nhds 1,
      ‖(localExpInverse : Mat N → Mat N) Y - (Y - 1)‖ ≤
        ε * ‖Y - 1‖ := by
  have hlittle :=
    (hasStrictFDerivAt_frobeniusLocalExpInverse N).hasFDerivAt.isLittleO
  have hevent := (Asymptotics.isLittleO_iff.mp hlittle) hε
  simpa only [localExpInverse_zero, sub_zero,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply] using hevent

/-- The logarithm of the coupled relative output has the same first-order
residual, uniformly over the Hilbert--Schmidt unit sphere and the angle torus. -/
theorem frobeniusLocalLog_uniform_taylor_unit (n : ℕ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (n + 1)),
      hsNormSq A.1 = 1 → ∀ (theta : Fin n → Real.Angle) (h : ℝ),
      |h| < δ →
        ‖frobeniusOrthogonalLocalLog (localRelativeOrthogonal n A theta h) -
          h • sweepResidual n A.1 theta‖ ≤ ε * |h| := by
  intro ε hε
  have hsqrt : 0 < Real.sqrt 2 + 1 := by positivity
  let c : ℝ := ε / (2 * (Real.sqrt 2 + 1))
  have hc : 0 < c := div_pos hε (mul_pos (by norm_num) hsqrt)
  have hlogEvent := eventually_frobeniusLocalExpInverse_linear_error
    (n + 1) hc
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp hlogEvent
  obtain ⟨δ₁, hδ₁, hremOne⟩ :=
    localRelativeOutput_uniform_taylor_unit n 1 zero_lt_one
  obtain ⟨δ₂, hδ₂, hremHalf⟩ :=
    localRelativeOutput_uniform_taylor_unit n (ε / 2) (half_pos hε)
  let δ := min δ₁ (min δ₂ (ρ / (Real.sqrt 2 + 1)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min hδ₁ (lt_min hδ₂ (div_pos hρ hsqrt))
  refine ⟨δ, hδ, ?_⟩
  intro A hA theta h hh
  let Y := localRelativeOutput n A.1 theta h
  let R := sweepResidual n A.1 theta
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
    exact norm_sweepResidual_le n A.1 theta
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
  have hYmem : Y ∈ Metric.ball (1 : Mat (n + 1)) ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hYlt
  have hlog := hρball hYmem
  have hlog' : ‖(localExpInverse : Mat (n + 1) → Mat (n + 1)) Y -
      (Y - 1)‖ ≤ (ε / 2) * |h| := by
    calc
      ‖(localExpInverse : Mat (n + 1) → Mat (n + 1)) Y - (Y - 1)‖ ≤
          c * ‖Y - 1‖ := hlog
      _ ≤ c * ((Real.sqrt 2 + 1) * |h|) :=
        mul_le_mul_of_nonneg_left hYnorm hc.le
      _ = (ε / 2) * |h| := by
        dsimp only [c]
        field_simp
  have hrem₂ : ‖Y - 1 - h • R‖ ≤ (ε / 2) * |h| := by
    simpa only [Y, R] using hremHalf A.1 hA theta h hh₂
  have hdecompLog :
      (localExpInverse : Mat (n + 1) → Mat (n + 1)) Y - h • R =
        ((localExpInverse : Mat (n + 1) → Mat (n + 1)) Y - (Y - 1)) +
          (Y - 1 - h • R) := by abel
  change ‖(localExpInverse : Mat (n + 1) → Mat (n + 1)) Y - h • R‖ ≤
    ε * |h|
  rw [hdecompLog]
  calc
    ‖((localExpInverse : Mat (n + 1) → Mat (n + 1)) Y - (Y - 1)) +
        (Y - 1 - h • R)‖ ≤
      ‖(localExpInverse : Mat (n + 1) → Mat (n + 1)) Y - (Y - 1)‖ +
        ‖Y - 1 - h • R‖ := norm_add_le _ _
    _ ≤ (ε / 2) * |h| + (ε / 2) * |h| := add_le_add hlog' hrem₂
    _ = ε * |h| := by ring

/-- Uniform, quantitative intrinsic-distance version of the local coupling.
The leading term is exactly the squared Hilbert--Schmidt norm of the
orthogonal projection residual; the displayed error is `o(h^2)` uniformly in
the unit skew direction and in all sweep angles. -/
theorem skewIntrinsicNNDist_localRelativeOrthogonal_sq_le (n : ℕ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (n + 1)),
      hsNormSq A.1 = 1 → ∀ (theta : Fin n → Real.Angle) (h : ℝ),
      |h| < δ →
        (skewIntrinsicNNDist 1 (localRelativeOrthogonal n A theta h) : ℝ) ^ 2 ≤
          h ^ 2 * hsNormSq (sweepResidual n A.1 theta) +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
  intro ε hε
  obtain ⟨δlog, hδlog, hlogTaylor⟩ :=
    frobeniusLocalLog_uniform_taylor_unit n ε hε
  have hintrinsic :=
    eventually_skewIntrinsicNNDist_one_le_frobeniusLocalLog (n + 1)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp hintrinsic
  obtain ⟨δout, hδout, houtTaylor⟩ :=
    localRelativeOutput_uniform_taylor_unit n 1 zero_lt_one
  have hsqrt : 0 < Real.sqrt 2 + 1 := by positivity
  let δ := min δlog (min δout (ρ / (Real.sqrt 2 + 1)))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min hδlog (lt_min hδout (div_pos hρ hsqrt))
  refine ⟨δ, hδ, ?_⟩
  intro A hA theta h hh
  let V := localRelativeOrthogonal n A theta h
  let L := frobeniusOrthogonalLocalLog V
  let R := sweepResidual n A.1 theta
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
    exact norm_sweepResidual_le n A.1 theta
  have houtRem :
      ‖localRelativeOutput n A.1 theta h - 1 - h • R‖ ≤ |h| := by
    simpa only [one_mul, R] using houtTaylor A.1 hA theta h hhout
  have houtNorm : ‖localRelativeOutput n A.1 theta h - 1‖ ≤
      (Real.sqrt 2 + 1) * |h| := by
    have hdecomp : localRelativeOutput n A.1 theta h - 1 =
        (localRelativeOutput n A.1 theta h - 1 - h • R) + h • R := by abel
    rw [hdecomp]
    calc
      ‖localRelativeOutput n A.1 theta h - 1 - h • R + h • R‖ ≤
          ‖localRelativeOutput n A.1 theta h - 1 - h • R‖ + ‖h • R‖ :=
        norm_add_le _ _
      _ ≤ |h| + |h| * Real.sqrt 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
      _ = (Real.sqrt 2 + 1) * |h| := by ring
  have houtLt : ‖localRelativeOutput n A.1 theta h - 1‖ < ρ := by
    calc
      ‖localRelativeOutput n A.1 theta h - 1‖ ≤
          (Real.sqrt 2 + 1) * |h| := houtNorm
      _ < (Real.sqrt 2 + 1) * (ρ / (Real.sqrt 2 + 1)) :=
        mul_lt_mul_of_pos_left hhρ hsqrt
      _ = ρ := by field_simp
  have hVmem : V ∈ Metric.ball (1 : OrthogonalMatrix (n + 1)) ρ := by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    change ‖localRelativeOutput n A.1 theta h - 1‖ < ρ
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

/-! ## Component-valued mean-square form -/

/-- The identity, bundled as a point of the determinant-one component. -/
def identityDetComponent (N : ℕ) : OrthogonalDetComponent N 1 :=
  ⟨(1 : OrthogonalMatrix N), by simp⟩

/-- The coupled relative output stays in the determinant-one component. -/
def localRelativeComponent (n : ℕ) (A : SkewMatrix (n + 1))
    (theta : Fin n → Real.Angle) (h : ℝ) :
  OrthogonalDetComponent (n + 1) 1 :=
  ⟨localRelativeOrthogonal n A theta h, by
    simp [localRelativeOrthogonal, Matrix.det_mul,
      Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.det_transpose, adjacentSweep_det]
    exact det_skewExp_eq_one (smulSkewMatrix h A)⟩

@[simp] theorem localRelativeComponent_val (n : ℕ)
    (A : SkewMatrix (n + 1)) (theta : Fin n → Real.Angle) (h : ℝ) :
    (localRelativeComponent n A theta h).1 =
      localRelativeOrthogonal n A theta h := rfl

@[simp] theorem componentIntrinsicNNDist_identity_localRelative (n : ℕ)
    (A : SkewMatrix (n + 1)) (theta : Fin n → Real.Angle) (h : ℝ) :
    componentIntrinsicNNDist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) =
      skewIntrinsicNNDist 1 (localRelativeOrthogonal n A theta h) := rfl

theorem continuous_localRelativeOrthogonal_angles (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Continuous (fun theta : Fin n → Real.Angle ↦
      localRelativeOrthogonal n A theta h) := by
  have hp : Continuous (fun theta : Fin n → Real.Angle ↦
      ((A.1, theta), h)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hcpl : Continuous (fun theta : Fin n → Real.Angle ↦
      coupledAngles n A.1 h theta) :=
    (continuous_coupledAngles_joint n).comp hp
  unfold localRelativeOrthogonal
  exact (((continuous_adjacentSweep n).inv.mul
    ((continuous_adjacentSweep n).comp hcpl)).mul continuous_const)

theorem continuous_localRelativeComponent_angles (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Continuous (fun theta : Fin n → Real.Angle ↦
      localRelativeComponent n A theta h) := by
  apply (orthogonalDetComponent_val_isEmbedding (n + 1) 1).continuous_iff.mpr
  exact continuous_localRelativeOrthogonal_angles n A h

@[simp] theorem dist_identity_localRelativeComponent (n : ℕ)
    (A : SkewMatrix (n + 1)) (theta : Fin n → Real.Angle) (h : ℝ) :
    dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) =
      (skewIntrinsicNNDist 1 (localRelativeOrthogonal n A theta h) : ℝ) := by
  rw [← coe_nndist, nndist_orthogonalDetComponent,
    componentIntrinsicNNDist_identity_localRelative]

/-- The mean squared intrinsic cost of the explicit triangular angle
coupling, for a fixed infinitesimal direction. -/
def meanLocalIntrinsicSq (n : ℕ) (A : SkewMatrix (n + 1)) (h : ℝ) : ℝ :=
  ∫ theta : Fin n → Real.Angle,
    dist (identityDetComponent (n + 1))
      (localRelativeComponent n A theta h) ^ 2
    ∂(Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle))

theorem continuous_localIntrinsicSqCost (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Continuous (fun theta : Fin n → Real.Angle ↦
      dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) ^ 2) := by
  exact (continuous_const.dist
    (continuous_localRelativeComponent_angles n A h)).pow 2

theorem integrable_localIntrinsicSqCost (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Integrable (fun theta : Fin n → Real.Angle ↦
      dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) ^ 2)
      (Measure.pi fun _ : Fin n ↦
        (uniformAngle : Measure Real.Angle)) := by
  exact integrableOn_univ.mp
    (ContinuousOn.integrableOn_compact
      (μ := Measure.pi fun _ : Fin n ↦
        (uniformAngle : Measure Real.Angle))
      isCompact_univ (continuous_localIntrinsicSqCost n A h).continuousOn)

theorem meanLocalIntrinsicSq_nonneg (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    0 ≤ meanLocalIntrinsicSq n A h := by
  unfold meanLocalIntrinsicSq
  exact integral_nonneg fun theta ↦ sq_nonneg
    (dist (identityDetComponent (n + 1))
      (localRelativeComponent n A theta h))

theorem continuous_sweepResidualEnergy (n : ℕ) (A : Mat (n + 1)) :
    Continuous (fun theta : Fin n → Real.Angle ↦
      hsNormSq (sweepResidual n A theta)) := by
  have hcoeff (k : Fin n) : Continuous
      (fun theta : Fin n → Real.Angle ↦
        sweepProjectionCoefficient n A theta k) :=
    (continuous_sweepProjectionCoefficient_joint n k).comp
      (continuous_const.prodMk continuous_id)
  rw [show (fun theta : Fin n → Real.Angle ↦
      hsNormSq (sweepResidual n A theta)) =
      fun theta ↦ hsNormSq A - ∑ k,
        (sweepProjectionCoefficient n A theta k) ^ 2 by
    funext theta
    exact hsNormSq_sweepResidual n A theta]
  exact continuous_const.sub (continuous_finsetSum Finset.univ
    (fun k _ ↦ (hcoeff k).pow 2))

theorem integrable_sweepResidualEnergy (n : ℕ) (A : Mat (n + 1)) :
    Integrable (fun theta : Fin n → Real.Angle ↦
      hsNormSq (sweepResidual n A theta))
      (Measure.pi fun _ : Fin n ↦
        (uniformAngle : Measure Real.Angle)) := by
  exact integrableOn_univ.mp
    (ContinuousOn.integrableOn_compact
      (μ := Measure.pi fun _ : Fin n ↦
        (uniformAngle : Measure Real.Angle))
      isCompact_univ (continuous_sweepResidualEnergy n A).continuousOn)

/-- Uniform mean-square intrinsic bound for the explicit angle coupling.
The leading coefficient is the exact mean projection residual. -/
theorem meanLocalIntrinsicSq_le (n : ℕ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (n + 1)),
      hsNormSq A.1 = 1 → ∀ h : ℝ, |h| < δ →
        meanLocalIntrinsicSq n A h ≤
          h ^ 2 * meanSweepResidualEnergy n A.1 +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, hpoint⟩ :=
    skewIntrinsicNNDist_localRelativeOrthogonal_sq_le n ε hε
  refine ⟨δ, hδ, ?_⟩
  intro A hA h hh
  let μ : Measure (Fin n → Real.Angle) :=
    Measure.pi fun _ : Fin n ↦ (uniformAngle : Measure Real.Angle)
  letI : IsProbabilityMeasure μ := by infer_instance
  have hcost : Integrable (fun theta : Fin n → Real.Angle ↦
      dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) ^ 2) μ := by
    simpa only [μ] using integrable_localIntrinsicSqCost n A h
  have hres : Integrable (fun theta : Fin n → Real.Angle ↦
      hsNormSq (sweepResidual n A.1 theta)) μ := by
    simpa only [μ] using integrable_sweepResidualEnergy n A.1
  have hupper : Integrable (fun theta : Fin n → Real.Angle ↦
      h ^ 2 * hsNormSq (sweepResidual n A.1 theta) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2) μ :=
    (hres.const_mul (h ^ 2)).add (integrable_const _)
  unfold meanLocalIntrinsicSq meanSweepResidualEnergy
  change (∫ theta : Fin n → Real.Angle,
      dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) ^ 2 ∂μ) ≤
    h ^ 2 * (∫ theta : Fin n → Real.Angle,
      hsNormSq (sweepResidual n A.1 theta) ∂μ) +
      (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2
  calc
    (∫ theta : Fin n → Real.Angle,
        dist (identityDetComponent (n + 1))
          (localRelativeComponent n A theta h) ^ 2 ∂μ) ≤
        ∫ theta : Fin n → Real.Angle,
          (h ^ 2 * hsNormSq (sweepResidual n A.1 theta) +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2) ∂μ := by
      apply integral_mono hcost hupper
      intro theta
      simpa only [dist_identity_localRelativeComponent] using
        hpoint A hA theta h hh
    _ = h ^ 2 * (∫ theta : Fin n → Real.Angle,
          hsNormSq (sweepResidual n A.1 theta) ∂μ) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
      rw [integral_add (hres.const_mul (h ^ 2)) (integrable_const _),
        integral_const_mul, integral_const]
      simp

/-- Permutation conjugation, bundled as an operation on skew matrices. -/
def permutedSkewMatrix {N : ℕ} (sigma : Equiv.Perm (Fin N))
    (A : SkewMatrix N) : SkewMatrix N :=
  ⟨permuteConjugate sigma A.1,
    permuteConjugate_transpose sigma A.1 A.2⟩

@[simp] theorem permutedSkewMatrix_coe {N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (A : SkewMatrix N) :
    (permutedSkewMatrix sigma A).1 = permuteConjugate sigma A.1 := rfl

@[simp] theorem hsNormSq_permutedSkewMatrix {N : ℕ}
    (sigma : Equiv.Perm (Fin N)) (A : SkewMatrix N) :
    hsNormSq (permutedSkewMatrix sigma A).1 = hsNormSq A.1 := by
  exact hsNormSq_permuteConjugate sigma A.1

/-- After the parity-preserving random relabelling, the explicit angle
coupling has the manuscript's exact squared contraction coefficient, plus a
uniform `o(h²)` term.  The matrix dimension is `n+1`, so the leading RMS
factor is `contractionRate (n+1) = sqrt (1 - 2/(n+1))`. -/
theorem expect_fixedParity_meanLocalIntrinsicSq_le
    (n : ℕ) (hn : 2 ≤ n) (odd : Bool) (A : SkewMatrix (n + 1))
    (hA : hsNormSq A.1 = 1) {r s : Fin (n + 1)} (hrs : r ≠ s) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      (𝔼 sigma : ContinuousParityGroup n,
        meanLocalIntrinsicSq n
          (permutedSkewMatrix (parityPermutation odd r s sigma) A) h) ≤
        (contractionRate (n + 1) ^ 2 +
          (Real.sqrt 2 * ε + ε ^ 2 / 2)) * h ^ 2 := by
  intro ε hε
  obtain ⟨δ, hδ, hmean⟩ := meanLocalIntrinsicSq_le n ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  calc
    (𝔼 sigma : ContinuousParityGroup n,
        meanLocalIntrinsicSq n
          (permutedSkewMatrix (parityPermutation odd r s sigma) A) h) ≤
        (𝔼 sigma : ContinuousParityGroup n,
          (h ^ 2 * meanSweepResidualEnergy n
              (permutedSkewMatrix
                (parityPermutation odd r s sigma) A).1 +
            (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2)) := by
      apply Finset.expect_le_expect
      intro sigma _
      exact hmean
        (permutedSkewMatrix (parityPermutation odd r s sigma) A)
        (by simpa using hA) h hh
    _ = h ^ 2 * (𝔼 sigma : ContinuousParityGroup n,
          meanSweepResidualEnergy n
            (permuteConjugate (parityPermutation odd r s sigma) A.1)) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        Fintype.expect_const]
      simp only [permutedSkewMatrix_coe]
    _ = (contractionRate (n + 1) ^ 2 +
          (Real.sqrt 2 * ε + ε ^ 2 / 2)) * h ^ 2 := by
      rw [expect_fixedParity_meanSweepResidualEnergy_contractionRate
        n hn odd A.1 A.2 hrs, hA]
      ring

/-- Epsilon-free `o(h²)` formulation of the fixed-parity local contraction:
the excess squared coefficient can be made arbitrarily small, uniformly over
all Hilbert--Schmidt unit skew directions. -/
theorem expect_fixedParity_meanLocalIntrinsicSq_le_add
    (n : ℕ) (hn : 2 ≤ n) (odd : Bool) (A : SkewMatrix (n + 1))
    (hA : hsNormSq A.1 = 1) {r s : Fin (n + 1)} (hrs : r ≠ s) :
    ∀ η > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      (𝔼 sigma : ContinuousParityGroup n,
        meanLocalIntrinsicSq n
          (permutedSkewMatrix (parityPermutation odd r s sigma) A) h) ≤
        (contractionRate (n + 1) ^ 2 + η) * h ^ 2 := by
  intro η hη
  let ε : ℝ := min 1 (η / 3)
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min zero_lt_one (div_pos hη (by norm_num))
  obtain ⟨δ, hδ, hbound⟩ :=
    expect_fixedParity_meanLocalIntrinsicSq_le n hn odd A hA hrs ε hε
  have hε0 : 0 ≤ ε := hε.le
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    exact min_le_left _ _
  have hεη : ε ≤ η / 3 := by
    dsimp only [ε]
    exact min_le_right _ _
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtMul : Real.sqrt 2 * ε ≤ 2 * ε :=
    mul_le_mul_of_nonneg_right hsqrt hε0
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have herr : Real.sqrt 2 * ε + ε ^ 2 / 2 ≤ η := by
    nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  exact (hbound h hh).trans
    (mul_le_mul_of_nonneg_right
      (add_le_add_right herr (contractionRate (n + 1) ^ 2))
      (sq_nonneg h))

/-- Root-mean-square version: the explicit coupling has local factor
`contractionRate (n+1) + o(1)`, uniformly over unit skew directions. -/
theorem expect_fixedParity_rmsLocalIntrinsic_le_add
    (n : ℕ) (hn : 2 ≤ n) (odd : Bool) (A : SkewMatrix (n + 1))
    (hA : hsNormSq A.1 = 1) {r s : Fin (n + 1)} (hrs : r ≠ s) :
    ∀ η > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      Real.sqrt (𝔼 sigma : ContinuousParityGroup n,
        meanLocalIntrinsicSq n
          (permutedSkewMatrix (parityPermutation odd r s sigma) A) h) ≤
        (contractionRate (n + 1) + η) * |h| := by
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ :=
    expect_fixedParity_meanLocalIntrinsicSq_le_add
      n hn odd A hA hrs (η ^ 2) (sq_pos_of_pos hη)
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  rw [Real.sqrt_le_iff]
  constructor
  · exact mul_nonneg
      (add_nonneg (contractionRate_nonneg (n + 1)) hη.le)
      (abs_nonneg h)
  · calc
      (𝔼 sigma : ContinuousParityGroup n,
          meanLocalIntrinsicSq n
            (permutedSkewMatrix (parityPermutation odd r s sigma) A) h) ≤
          (contractionRate (n + 1) ^ 2 + η ^ 2) * h ^ 2 :=
        hbound h hh
      _ ≤ (contractionRate (n + 1) + η) ^ 2 * h ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg h)
        nlinarith [mul_nonneg (contractionRate_nonneg (n + 1)) hη.le]
      _ = ((contractionRate (n + 1) + η) * |h|) ^ 2 := by
        rw [← sq_abs h]
        ring

/-! ## The explicit angle coupling as a point-law coupling -/

/-- Independent product-uniform angles, bundled as a probability measure. -/
def uniformAngleVector (n : ℕ) :
    ProbabilityMeasure (Fin n → Real.Angle) :=
  ProbabilityMeasure.pi fun _ : Fin n ↦ uniformAngle

/-- The unperturbed adjacent sweep in the determinant-one component. -/
def localBaseSweepComponent (n : ℕ) (theta : Fin n → Real.Angle) :
    OrthogonalDetComponent (n + 1) 1 :=
  ⟨adjacentSweep n theta, adjacentSweep_det n theta⟩

/-- The adjacent sweep followed by the small skew exponential. -/
def localPerturbedSweepComponent (n : ℕ) (A : SkewMatrix (n + 1))
    (h : ℝ) (theta : Fin n → Real.Angle) :
    OrthogonalDetComponent (n + 1) 1 :=
  ⟨adjacentSweep n theta * skewExp (smulSkewMatrix h A), by
    change Matrix.det ((adjacentSweep n theta).1 *
      (skewExp (smulSkewMatrix h A)).1) = 1
    rw [Matrix.det_mul, adjacentSweep_det, det_skewExp_eq_one, one_mul]⟩

@[simp] theorem localBaseSweepComponent_val (n : ℕ)
    (theta : Fin n → Real.Angle) :
    (localBaseSweepComponent n theta).1 = adjacentSweep n theta := rfl

@[simp] theorem localPerturbedSweepComponent_val (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ)
    (theta : Fin n → Real.Angle) :
    (localPerturbedSweepComponent n A h theta).1 =
      adjacentSweep n theta * skewExp (smulSkewMatrix h A) := rfl

theorem continuous_localBaseSweepComponent (n : ℕ) :
    Continuous (localBaseSweepComponent n) := by
  apply (orthogonalDetComponent_val_isEmbedding (n + 1) 1).continuous_iff.mpr
  exact continuous_adjacentSweep n

theorem continuous_localPerturbedSweepComponent (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Continuous (localPerturbedSweepComponent n A h) := by
  apply (orthogonalDetComponent_val_isEmbedding (n + 1) 1).continuous_iff.mpr
  exact (continuous_adjacentSweep n).mul continuous_const

/-- Law of an unperturbed adjacent sweep in the identity component. -/
def localBaseSweepLaw (n : ℕ) :
    ProbabilityMeasure (OrthogonalDetComponent (n + 1) 1) :=
  (uniformAngleVector n).map
    (continuous_localBaseSweepComponent n).measurable.aemeasurable

/-- Law of an adjacent sweep followed by `exp(hA)`. -/
def localPerturbedSweepLaw (n : ℕ) (A : SkewMatrix (n + 1)) (h : ℝ) :
    ProbabilityMeasure (OrthogonalDetComponent (n + 1) 1) :=
  (uniformAngleVector n).map
    (continuous_localPerturbedSweepComponent n A h).measurable.aemeasurable

/-- The actual pair of outputs in the triangular angle coupling. -/
def localAngleCouplingMap (n : ℕ) (A : SkewMatrix (n + 1)) (h : ℝ)
    (theta : Fin n → Real.Angle) :
    OrthogonalDetComponent (n + 1) 1 ×
      OrthogonalDetComponent (n + 1) 1 :=
  (localBaseSweepComponent n theta,
    localPerturbedSweepComponent n A h (coupledAngles n A.1 h theta))

theorem continuous_localAngleCouplingMap (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Continuous (localAngleCouplingMap n A h) := by
  have hp : Continuous (fun theta : Fin n → Real.Angle ↦
      ((A.1, theta), h)) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hcpl : Continuous (fun theta : Fin n → Real.Angle ↦
      coupledAngles n A.1 h theta) :=
    (continuous_coupledAngles_joint n).comp hp
  exact (continuous_localBaseSweepComponent n).prodMk
    ((continuous_localPerturbedSweepComponent n A h).comp hcpl)

/-- The product-uniform angle law pushed through the explicit triangular
coupling.  Its second marginal is correct by exact Haar preservation of the
triangular angle shift. -/
noncomputable def localAngleCoupling (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    Coupling (localBaseSweepLaw n) (localPerturbedSweepLaw n A h) where
  joint := (uniformAngleVector n).map
    (continuous_localAngleCouplingMap n A h).measurable.aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, localBaseSweepLaw]
    rw [Measure.map_map measurable_fst
      (continuous_localAngleCouplingMap n A h).measurable]
    rfl
  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map, localPerturbedSweepLaw]
    rw [Measure.map_map measurable_snd
      (continuous_localAngleCouplingMap n A h).measurable]
    change Measure.map (localPerturbedSweepComponent n A h ∘
        coupledAngles n A.1 h)
        (uniformAngleVector n : Measure (Fin n → Real.Angle)) =
      Measure.map (localPerturbedSweepComponent n A h)
        (uniformAngleVector n : Measure (Fin n → Real.Angle))
    rw [← Measure.map_map
      (continuous_localPerturbedSweepComponent n A h).measurable
      (measurePreserving_coupledAngles n A.1 h).measurable]
    change Measure.map (localPerturbedSweepComponent n A h)
        (Measure.map (coupledAngles n A.1 h)
          (Measure.pi fun _ : Fin n ↦
            (uniformAngle : Measure Real.Angle))) =
      Measure.map (localPerturbedSweepComponent n A h)
        (Measure.pi fun _ : Fin n ↦
          (uniformAngle : Measure Real.Angle))
    rw [(measurePreserving_coupledAngles n A.1 h).map_eq]

theorem nndist_localAngleCouplingMap (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ)
    (theta : Fin n → Real.Angle) :
    nndist (localAngleCouplingMap n A h theta).1
        (localAngleCouplingMap n A h theta).2 =
      nndist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) := by
  rw [nndist_orthogonalDetComponent, nndist_orthogonalDetComponent]
  change skewIntrinsicNNDist (adjacentSweep n theta)
      (adjacentSweep n (coupledAngles n A.1 h theta) *
        skewExp (smulSkewMatrix h A)) =
    skewIntrinsicNNDist 1 (localRelativeOrthogonal n A theta h)
  calc
    skewIntrinsicNNDist (adjacentSweep n theta)
        (adjacentSweep n (coupledAngles n A.1 h theta) *
          skewExp (smulSkewMatrix h A)) =
      skewIntrinsicNNDist
        ((adjacentSweep n theta)⁻¹ * adjacentSweep n theta)
        ((adjacentSweep n theta)⁻¹ *
          (adjacentSweep n (coupledAngles n A.1 h theta) *
            skewExp (smulSkewMatrix h A))) :=
      (skewIntrinsicNNDist_mul_left (adjacentSweep n theta)⁻¹
        (adjacentSweep n theta)
        (adjacentSweep n (coupledAngles n A.1 h theta) *
          skewExp (smulSkewMatrix h A))).symm
    _ = skewIntrinsicNNDist 1
        (localRelativeOrthogonal n A theta h) := by
      rw [localRelativeOrthogonal]
      simp [inv_mul_cancel, mul_assoc]

theorem dist_localAngleCouplingMap (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ)
    (theta : Fin n → Real.Angle) :
    dist (localAngleCouplingMap n A h theta).1
        (localAngleCouplingMap n A h theta).2 =
      dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) := by
  have hdist := congrArg (fun q : NNReal ↦ (q : ℝ))
    (nndist_localAngleCouplingMap n A h theta)
  simpa only [coe_nndist] using hdist

/-- The quadratic transport cost of the explicit point-law coupling is
exactly the real mean-square intrinsic cost used above. -/
theorem localAngleCoupling_pCost_two (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    (localAngleCoupling n A h).pCost 2 =
      ENNReal.ofReal (meanLocalIntrinsicSq n A h) := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ 2
      ∂Measure.map (localAngleCouplingMap n A h)
        (uniformAngleVector n : Measure (Fin n → Real.Angle))) = _
  rw [lintegral_map (measurable_edist.pow_const 2)
    (continuous_localAngleCouplingMap n A h).measurable]
  have hpoint (theta : Fin n → Real.Angle) :
      edist (localAngleCouplingMap n A h theta).1
          (localAngleCouplingMap n A h theta).2 ^ 2 =
        ENNReal.ofReal
          (dist (identityDetComponent (n + 1))
            (localRelativeComponent n A theta h) ^ 2) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg,
      dist_localAngleCouplingMap]
  simp_rw [hpoint]
  change (∫⁻ theta : Fin n → Real.Angle,
      ENNReal.ofReal
        (dist (identityDetComponent (n + 1))
          (localRelativeComponent n A theta h) ^ 2)
      ∂(Measure.pi fun _ : Fin n ↦
        (uniformAngle : Measure Real.Angle))) =
    ENNReal.ofReal (∫ theta : Fin n → Real.Angle,
      dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h) ^ 2
      ∂(Measure.pi fun _ : Fin n ↦
        (uniformAngle : Measure Real.Angle)))
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_localIntrinsicSqCost n A h)
    (Filter.Eventually.of_forall fun theta ↦
      sq_nonneg (dist (identityDetComponent (n + 1))
        (localRelativeComponent n A theta h)))]

/-- Point-law `W₂` bound supplied directly by the triangular coupling. -/
theorem wassersteinTwo_localAngleLaws_le (n : ℕ)
    (A : SkewMatrix (n + 1)) (h : ℝ) :
    wasserstein 2 (localBaseSweepLaw n) (localPerturbedSweepLaw n A h) ≤
      (ENNReal.ofReal (meanLocalIntrinsicSq n A h)) ^ ((2 : ℝ)⁻¹) := by
  have hw := wasserstein_le_of_coupling 2 (by norm_num)
    (localAngleCoupling n A h)
  rw [localAngleCoupling_pCost_two] at hw
  convert hw using 1 <;> norm_num

/-! ## Fixed-parity coupling for the corrected component kernel -/

/-- The skew direction seen after conditioning on the permutation in a
corrected fixed-parity sweep. -/
def correctedCouplingDirection (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (A : SkewMatrix (d + 1)) (sigma : ComponentEvenPermutation (d + 1)) :
    SkewMatrix (d + 1) :=
  permutedSkewMatrix (componentParityPermutation d hd odd sigma) A

/-- Apply the triangular angle correction selected by the sampled
permutation, leaving that permutation unchanged. -/
def correctedCoupledRandomness (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (A : SkewMatrix (d + 1)) (h : ℝ) (omega : ComponentSweepRandomness d) :
    ComponentSweepRandomness d :=
  (coupledAngles d (correctedCouplingDirection d hd odd A omega.2).1
      h omega.1,
    omega.2)

theorem continuous_correctedCoupledRandomness (d : ℕ) (hd : 1 ≤ d)
    (odd : Bool) (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (correctedCoupledRandomness d hd odd A h) := by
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
  exact ((continuous_coupledAngles_joint d).comp hp).prodMk continuous_snd

/-- The permutation-dependent triangular angle correction preserves the
full product law of angles and the uniform parity-class permutation. -/
theorem measurePreserving_correctedCoupledRandomness
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    MeasurePreserving (correctedCoupledRandomness d hd odd A h)
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) := by
  let μ : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  let ν : Measure (ComponentEvenPermutation (d + 1)) :=
    componentFiniteUniformProbability (ComponentEvenPermutation (d + 1))
  let g : ComponentEvenPermutation (d + 1) →
      (Fin d → Real.Angle) → (Fin d → Real.Angle) :=
    fun sigma theta ↦ coupledAngles d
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
    exact ((continuous_coupledAngles_joint d).comp hp).measurable
  have hgmap : ∀ᵐ sigma ∂ν, Measure.map (g sigma) μ = μ :=
    Filter.Eventually.of_forall fun sigma ↦
      (measurePreserving_coupledAngles d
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
  have hfun : correctedCoupledRandomness d hd odd A h =
      Prod.swap ∘
        (fun p : ComponentEvenPermutation (d + 1) ×
          (Fin d → Real.Angle) ↦ (p.1, g p.1 p.2)) ∘
        Prod.swap := by
    funext omega
    rfl
  rw [hfun]
  simpa only [μ, ν, componentSweepParameterLaw,
    ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_pi] using htotal

/-! ## The corrected component point-law coupling -/

/-- A skew exponential, bundled in the determinant-one component. -/
def skewExpDetComponent {N : ℕ} (B : SkewMatrix N) :
    OrthogonalDetComponent N 1 :=
  ⟨skewExp B, det_skewExp_eq_one B⟩

@[simp] theorem skewExpDetComponent_val {N : ℕ} (B : SkewMatrix N) :
    (skewExpDetComponent B).1 = skewExp B := rfl

/-- Left multiplication of a component point by a small skew exponential. -/
def skewExpLeftComponent {N : ℕ} (A : SkewMatrix N) (h : ℝ)
    (U : OrthogonalDetComponent N 1) : OrthogonalDetComponent N 1 :=
  skewExpDetComponent (smulSkewMatrix h A) * U

@[simp] theorem skewExpLeftComponent_val {N : ℕ} (A : SkewMatrix N)
    (h : ℝ) (U : OrthogonalDetComponent N 1) :
    (skewExpLeftComponent A h U).1 =
      skewExp (smulSkewMatrix h A) * U.1 := rfl

/-- The direction selected by the corrected-kernel permutation is ordinary
orthogonal conjugation by its permutation matrix. -/
theorem correctedCouplingDirection_eq_conjugateSkew
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (A : SkewMatrix (d + 1))
    (sigma : ComponentEvenPermutation (d + 1)) :
    correctedCouplingDirection d hd odd A sigma =
      conjugateSkew
        (permutationOrthogonal (d + 1)
          (componentParityPermutation d hd odd sigma)) A := by
  apply Subtype.ext
  rfl

theorem smulSkewMatrix_conjugateSkew {N : ℕ} (h : ℝ)
    (U : OrthogonalMatrix N) (A : SkewMatrix N) :
    smulSkewMatrix h (conjugateSkew U A) =
      conjugateSkew U (smulSkewMatrix h A) := by
  apply Subtype.ext
  simp only [smulSkewMatrix_coe, conjugateSkew_coe]
  rw [Matrix.mul_smul, Matrix.smul_mul]

theorem skewExp_smul_correctedCouplingDirection
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool) (A : SkewMatrix (d + 1))
    (h : ℝ) (sigma : ComponentEvenPermutation (d + 1)) :
    skewExp (smulSkewMatrix h
      (correctedCouplingDirection d hd odd A sigma)) =
      permutationOrthogonal (d + 1)
          (componentParityPermutation d hd odd sigma) *
        skewExp (smulSkewMatrix h A) *
        (permutationOrthogonal (d + 1)
          (componentParityPermutation d hd odd sigma))⁻¹ := by
  rw [correctedCouplingDirection_eq_conjugateSkew,
    smulSkewMatrix_conjugateSkew, skewExp_conjugateSkew]

/-- After cancelling the common input and parity reflection, the corrected
kernel coupling has exactly the local triangular-coupling distance. -/
theorem nndist_correctedComponentCoupledOutput_eq_localAngle
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ)
    (omega : ComponentSweepRandomness d) :
    nndist
        (correctedComponentSweepAt d hd odd U omega)
        (correctedComponentSweepAt d hd odd
          (skewExpLeftComponent A h U)
          (correctedCoupledRandomness d hd odd A h omega)) =
      nndist
        (localAngleCouplingMap d
          (correctedCouplingDirection d hd odd A omega.2) h omega.1).1
        (localAngleCouplingMap d
          (correctedCouplingDirection d hd odd A omega.2) h omega.1).2 := by
  simp only [nndist_orthogonalDetComponent]
  change skewIntrinsicNNDist
      ((adjacentSweep d omega.1 *
          permutationOrthogonal (d + 1)
            (componentParityPermutation d hd odd omega.2)) * U.1 *
        componentParityReflection d hd odd)
      ((adjacentSweep d
          (coupledAngles d
            (correctedCouplingDirection d hd odd A omega.2).1 h omega.1) *
          permutationOrthogonal (d + 1)
            (componentParityPermutation d hd odd omega.2)) *
          (skewExp (smulSkewMatrix h A) * U.1) *
        componentParityReflection d hd odd) =
    skewIntrinsicNNDist (adjacentSweep d omega.1)
      (adjacentSweep d
          (coupledAngles d
            (correctedCouplingDirection d hd odd A omega.2).1 h omega.1) *
        skewExp (smulSkewMatrix h
          (correctedCouplingDirection d hd odd A omega.2)))
  let P := permutationOrthogonal (d + 1)
    (componentParityPermutation d hd odd omega.2)
  let Q := adjacentSweep d omega.1
  let Q' := adjacentSweep d
    (coupledAngles d
      (correctedCouplingDirection d hd odd A omega.2).1 h omega.1)
  let E := skewExp (smulSkewMatrix h A)
  let J := componentParityReflection d hd odd
  have hconj : skewExp (smulSkewMatrix h
      (correctedCouplingDirection d hd odd A omega.2)) = P * E * P⁻¹ := by
    exact skewExp_smul_correctedCouplingDirection d hd odd A h omega.2
  change skewIntrinsicNNDist ((Q * P) * U.1 * J)
      ((Q' * P) * (E * U.1) * J) =
    skewIntrinsicNNDist Q
      (Q' * skewExp (smulSkewMatrix h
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
          (correctedCouplingDirection d hd odd A omega.2))) := by
      rw [hconj]

theorem dist_correctedComponentCoupledOutput_eq_localAngle
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ)
    (omega : ComponentSweepRandomness d) :
    dist
        (correctedComponentSweepAt d hd odd U omega)
        (correctedComponentSweepAt d hd odd
          (skewExpLeftComponent A h U)
          (correctedCoupledRandomness d hd odd A h omega)) =
      dist
        (localAngleCouplingMap d
          (correctedCouplingDirection d hd odd A omega.2) h omega.1).1
        (localAngleCouplingMap d
          (correctedCouplingDirection d hd odd A omega.2) h omega.1).2 := by
  have hdist := congrArg (fun q : NNReal ↦ (q : ℝ))
    (nndist_correctedComponentCoupledOutput_eq_localAngle
      d hd odd U A h omega)
  simpa only [coe_nndist] using hdist

theorem continuous_correctedComponentCouplingSqCost
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Continuous (fun omega : ComponentSweepRandomness d ↦
      dist
        (correctedComponentSweepAt d hd odd U omega)
        (correctedComponentSweepAt d hd odd
          (skewExpLeftComponent A h U)
          (correctedCoupledRandomness d hd odd A h omega)) ^ 2) := by
  exact ((continuous_correctedComponentSweepAt d hd odd U).dist
    ((continuous_correctedComponentSweepAt d hd odd
      (skewExpLeftComponent A h U)).comp
        (continuous_correctedCoupledRandomness d hd odd A h))).pow 2

theorem integrable_correctedComponentCouplingSqCost
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Integrable (fun omega : ComponentSweepRandomness d ↦
      dist
        (correctedComponentSweepAt d hd odd U omega)
        (correctedComponentSweepAt d hd odd
          (skewExpLeftComponent A h U)
          (correctedCoupledRandomness d hd odd A h omega)) ^ 2)
      (componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d)) := by
  exact integrableOn_univ.mp
    (ContinuousOn.integrableOn_compact
      (μ := (componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d)))
      isCompact_univ
      (continuous_correctedComponentCouplingSqCost
        d hd odd U A h).continuousOn)

/-- Integration against the finite uniform probability is the algebraic
`Fintype.expect` used by the isotropy theorem. -/
theorem integral_componentFiniteUniformProbability_eq_expect
    (α : Type*) [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype α] [Nonempty α] (f : α → ℝ) :
    (∫ a, f a ∂(componentFiniteUniformProbability α : Measure α)) =
      (𝔼 a : α, f a) := by
  rw [MeasureTheory.integral_fintype (Integrable.of_finite)]
  simp_rw [measureReal_def,
    componentFiniteUniformProbability_singleton]
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]
  rw [div_eq_mul_inv, mul_comm (Finset.univ.sum f)]
  rw [Finset.mul_sum]

/-- The mean squared cost of the corrected parameter coupling is precisely
the parity expectation of the local intrinsic mean-square cost. -/
theorem integral_correctedComponentCouplingSqCost_eq_expect
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    (∫ omega : ComponentSweepRandomness d,
      dist
        (correctedComponentSweepAt d hd odd U omega)
        (correctedComponentSweepAt d hd odd
          (skewExpLeftComponent A h U)
          (correctedCoupledRandomness d hd odd A h omega)) ^ 2
      ∂(componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d))) =
      (𝔼 sigma : ComponentEvenPermutation (d + 1),
        meanLocalIntrinsicSq d
          (correctedCouplingDirection d hd odd A sigma) h) := by
  let μ : Measure (Fin d → Real.Angle) :=
    Measure.pi fun _ : Fin d ↦ (uniformAngle : Measure Real.Angle)
  let ν : Measure (ComponentEvenPermutation (d + 1)) :=
    componentFiniteUniformProbability (ComponentEvenPermutation (d + 1))
  let f : ComponentSweepRandomness d → ℝ := fun omega ↦
    dist
      (correctedComponentSweepAt d hd odd U omega)
      (correctedComponentSweepAt d hd odd
        (skewExpLeftComponent A h U)
        (correctedCoupledRandomness d hd odd A h omega)) ^ 2
  have hf : Integrable f (μ.prod ν) := by
    simpa only [f, μ, ν, componentSweepParameterLaw,
      ProbabilityMeasure.toMeasure_prod,
      ProbabilityMeasure.toMeasure_pi] using
        integrable_correctedComponentCouplingSqCost d hd odd U A h
  change (∫ omega, f omega ∂μ.prod ν) = _
  rw [integral_prod_symm f hf]
  have hinner (sigma : ComponentEvenPermutation (d + 1)) :
      (∫ theta, f (theta, sigma) ∂μ) =
        meanLocalIntrinsicSq d
          (correctedCouplingDirection d hd odd A sigma) h := by
    unfold meanLocalIntrinsicSq
    apply integral_congr_ae
    filter_upwards [] with theta
    rw [show f (theta, sigma) =
        dist
          (localAngleCouplingMap d
            (correctedCouplingDirection d hd odd A sigma) h theta).1
          (localAngleCouplingMap d
            (correctedCouplingDirection d hd odd A sigma) h theta).2 ^ 2 by
      unfold f
      rw [dist_correctedComponentCoupledOutput_eq_localAngle]]
    rw [dist_localAngleCouplingMap]
  simp_rw [hinner]
  exact integral_componentFiniteUniformProbability_eq_expect
    (ComponentEvenPermutation (d + 1))
    (fun sigma ↦ meanLocalIntrinsicSq d
      (correctedCouplingDirection d hd odd A sigma) h)

/-- The explicit corrected-kernel coupling obtained by sharing the
permutation and applying the triangular angle translation on the second
copy. -/
noncomputable def correctedLocalSweepCoupling
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    Coupling (correctedComponentSweepPointLaw d hd odd U)
      (correctedComponentSweepPointLaw d hd odd
        (skewExpLeftComponent A h U)) :=
  correctedComponentSweepCouplingOfMeasurePreserving d hd odd U
    (skewExpLeftComponent A h U)
    (correctedCoupledRandomness d hd odd A h)
    (measurePreserving_correctedCoupledRandomness d hd odd A h)

/-- Exact quadratic transport cost of the corrected point-law coupling. -/
theorem correctedLocalSweepCoupling_pCost_two
    (d : ℕ) (hd : 1 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (h : ℝ) :
    (correctedLocalSweepCoupling d hd odd U A h).pCost 2 =
      ENNReal.ofReal
        (𝔼 sigma : ComponentEvenPermutation (d + 1),
          meanLocalIntrinsicSq d
            (correctedCouplingDirection d hd odd A sigma) h) := by
  rw [correctedLocalSweepCoupling,
    correctedComponentSweepCouplingOfMeasurePreserving_pCost_two]
  have hpoint (omega : ComponentSweepRandomness d) :
      edist
          (correctedComponentSweepAt d hd odd U omega)
          (correctedComponentSweepAt d hd odd
            (skewExpLeftComponent A h U)
            (correctedCoupledRandomness d hd odd A h omega)) ^ 2 =
        ENNReal.ofReal
          (dist
            (correctedComponentSweepAt d hd odd U omega)
            (correctedComponentSweepAt d hd odd
              (skewExpLeftComponent A h U)
              (correctedCoupledRandomness d hd odd A h omega)) ^ 2) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg]
  simp_rw [hpoint]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_correctedComponentCouplingSqCost d hd odd U A h)
    (Filter.Eventually.of_forall fun omega ↦ sq_nonneg
      (dist
        (correctedComponentSweepAt d hd odd U omega)
        (correctedComponentSweepAt d hd odd
          (skewExpLeftComponent A h U)
          (correctedCoupledRandomness d hd odd A h omega))))]
  rw [integral_correctedComponentCouplingSqCost_eq_expect]

/-- Uniform local squared transport estimate for corrected point laws in a
Hilbert--Schmidt unit direction.  This is the direct component-kernel form
of the manuscript's Taylor coupling estimate. -/
theorem correctedLocalSweepCoupling_pCost_two_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (hA : hsNormSq A.1 = 1) :
    ∀ η > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      (correctedLocalSweepCoupling d (by omega) odd U A h).pCost 2 ≤
        ENNReal.ofReal
          ((contractionRate (d + 1) ^ 2 + η) * h ^ 2) := by
  intro η hη
  obtain ⟨δ, hδ, hmean⟩ := expect_fixedParity_meanLocalIntrinsicSq_le_add
    d hd odd A hA
    (componentFirstIndex_ne_secondIndex d (by omega)) η hη
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  rw [correctedLocalSweepCoupling_pCost_two]
  apply ENNReal.ofReal_le_ofReal
  simpa only [correctedCouplingDirection, componentParityPermutation] using
    hmean h hh

/-- Corresponding local `W₂` estimate, still displayed as the square root
of the sharp quadratic coefficient. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_local_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (hA : hsNormSq A.1 = 1) :
    ∀ η > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd
            (skewExpLeftComponent A h U)) ≤
        (ENNReal.ofReal
          ((contractionRate (d + 1) ^ 2 + η) * h ^ 2)) ^
            ((2 : ℝ)⁻¹) := by
  intro η hη
  obtain ⟨δ, hδ, hcost⟩ :=
    correctedLocalSweepCoupling_pCost_two_le_add
      d hd odd U A hA η hη
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  exact (wasserstein_le_of_coupling 2 (by norm_num)
    (correctedLocalSweepCoupling d (by omega) odd U A h)).trans
      (ENNReal.rpow_le_rpow (hcost h hh) (by positivity))

/-- The local point-law estimate in the linear `r + o(1)` form needed for
path coupling. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_unit_local_rate_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    (U : OrthogonalDetComponent (d + 1) 1)
    (A : SkewMatrix (d + 1)) (hA : hsNormSq A.1 = 1) :
    ∀ ε > 0, ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd
            (skewExpLeftComponent A h U)) ≤
        ENNReal.ofReal ((contractionRate (d + 1) + ε) * |h|) := by
  intro ε hε
  obtain ⟨δ, hδ, hrms⟩ := expect_fixedParity_rmsLocalIntrinsic_le_add
    d hd odd A hA
    (componentFirstIndex_ne_secondIndex d (by omega)) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro h hh
  let M : ℝ := 𝔼 sigma : ComponentEvenPermutation (d + 1),
    meanLocalIntrinsicSq d
      (correctedCouplingDirection d (by omega) odd A sigma) h
  have hrms' : Real.sqrt M ≤
      (contractionRate (d + 1) + ε) * |h| := by
    simpa only [M, correctedCouplingDirection, componentParityPermutation] using
      hrms h hh
  have hM : M ≤ ((contractionRate (d + 1) + ε) * |h|) ^ 2 :=
    (Real.sqrt_le_iff.mp hrms').2
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [wasserstein_two_pow_two]
  calc
    optimalCost 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd
          (skewExpLeftComponent A h U)) ≤
      (correctedLocalSweepCoupling d (by omega) odd U A h).pCost 2 :=
        optimalCost_le_pCost 2 _
    _ = ENNReal.ofReal M := by
      rw [correctedLocalSweepCoupling_pCost_two]
    _ ≤ ENNReal.ofReal
        (((contractionRate (d + 1) + ε) * |h|) ^ 2) :=
      ENNReal.ofReal_le_ofReal hM
    _ = ENNReal.ofReal
        ((contractionRate (d + 1) + ε) * |h|) ^ 2 := by
      rw [ENNReal.ofReal_pow]
      exact mul_nonneg
        (add_nonneg (contractionRate_nonneg _) hε.le) (abs_nonneg _)

/-- Uniform form of the corrected-direction mean-square estimate: the scale
does not depend on the unit skew direction (nor on the base point). -/
theorem expect_correctedDirection_meanLocalIntrinsicSq_uniform_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ η > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ h : ℝ, |h| < δ →
        (𝔼 sigma : ComponentEvenPermutation (d + 1),
          meanLocalIntrinsicSq d
            (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
          (contractionRate (d + 1) ^ 2 + η) * h ^ 2 := by
  intro η hη
  let ε : ℝ := min 1 (η / 3)
  have hε : 0 < ε := by
    dsimp only [ε]
    exact lt_min zero_lt_one (div_pos hη (by norm_num))
  obtain ⟨δ, hδ, hmean⟩ := meanLocalIntrinsicSq_le d ε hε
  have hε0 : 0 ≤ ε := hε.le
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    exact min_le_left _ _
  have hεη : ε ≤ η / 3 := by
    dsimp only [ε]
    exact min_le_right _ _
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrtMul : Real.sqrt 2 * ε ≤ 2 * ε :=
    mul_le_mul_of_nonneg_right hsqrt hε0
  have hεsq : ε ^ 2 ≤ ε := by nlinarith
  have herr : Real.sqrt 2 * ε + ε ^ 2 / 2 ≤ η := by
    nlinarith
  refine ⟨δ, hδ, ?_⟩
  intro A hA h hh
  calc
    (𝔼 sigma : ComponentEvenPermutation (d + 1),
        meanLocalIntrinsicSq d
          (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
      (𝔼 sigma : ComponentEvenPermutation (d + 1),
        (h ^ 2 * meanSweepResidualEnergy d
            (correctedCouplingDirection d (by omega) odd A sigma).1 +
          (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2)) := by
      apply Finset.expect_le_expect
      intro sigma _
      exact hmean
        (correctedCouplingDirection d (by omega) odd A sigma)
        (by simpa [correctedCouplingDirection] using hA) h hh
    _ = h ^ 2 * (𝔼 sigma : ComponentEvenPermutation (d + 1),
          meanSweepResidualEnergy d
            (permuteConjugate
              (componentParityPermutation d (by omega) odd sigma) A.1)) +
        (Real.sqrt 2 * ε + ε ^ 2 / 2) * h ^ 2 := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect,
        Fintype.expect_const]
      simp only [correctedCouplingDirection, permutedSkewMatrix_coe]
    _ = (contractionRate (d + 1) ^ 2 +
          (Real.sqrt 2 * ε + ε ^ 2 / 2)) * h ^ 2 := by
      simp only [componentParityPermutation]
      rw [expect_fixedParity_meanSweepResidualEnergy_contractionRate
        d hd odd A.1 A.2
        (componentFirstIndex_ne_secondIndex d (by omega)), hA]
      ring
    _ ≤ (contractionRate (d + 1) ^ 2 + η) * h ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (add_le_add le_rfl herr) (sq_nonneg h)

/-- Uniform RMS form of the corrected-direction Taylor estimate. -/
theorem expect_correctedDirection_rmsLocalIntrinsic_uniform_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ ε > 0, ∃ δ > 0, ∀ (A : SkewMatrix (d + 1)),
      hsNormSq A.1 = 1 → ∀ h : ℝ, |h| < δ →
        Real.sqrt
          (𝔼 sigma : ComponentEvenPermutation (d + 1),
            meanLocalIntrinsicSq d
              (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
          (contractionRate (d + 1) + ε) * |h| := by
  intro ε hε
  obtain ⟨δ, hδ, hmean⟩ :=
    expect_correctedDirection_meanLocalIntrinsicSq_uniform_le_add
      d hd odd (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, ?_⟩
  intro A hA h hh
  rw [Real.sqrt_le_iff]
  constructor
  · exact mul_nonneg
      (add_nonneg (contractionRate_nonneg _) hε.le) (abs_nonneg _)
  · calc
      (𝔼 sigma : ComponentEvenPermutation (d + 1),
          meanLocalIntrinsicSq d
            (correctedCouplingDirection d (by omega) odd A sigma) h) ≤
        (contractionRate (d + 1) ^ 2 + ε ^ 2) * h ^ 2 :=
          hmean A hA h hh
      _ ≤ (contractionRate (d + 1) + ε) ^ 2 * h ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg h)
        nlinarith [mul_nonneg (contractionRate_nonneg (d + 1)) hε.le]
      _ = ((contractionRate (d + 1) + ε) * |h|) ^ 2 := by
        rw [← sq_abs h]
        ring

/-- Uniform local `W₂` bound over both the base point and every unit skew
direction. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_unit_uniform_local
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (A : SkewMatrix (d + 1)), hsNormSq A.1 = 1 →
        ∀ h : ℝ, |h| < δ →
          wasserstein 2
              (correctedComponentSweepPointLaw d (by omega) odd U)
              (correctedComponentSweepPointLaw d (by omega) odd
                (skewExpLeftComponent A h U)) ≤
            ENNReal.ofReal ((contractionRate (d + 1) + ε) * |h|) := by
  intro ε hε
  obtain ⟨δ, hδ, hrms⟩ :=
    expect_correctedDirection_rmsLocalIntrinsic_uniform_le_add
      d hd odd ε hε
  refine ⟨δ, hδ, ?_⟩
  intro U A hA h hh
  let M : ℝ := 𝔼 sigma : ComponentEvenPermutation (d + 1),
    meanLocalIntrinsicSq d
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
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd
          (skewExpLeftComponent A h U)) ≤
      (correctedLocalSweepCoupling d (by omega) odd U A h).pCost 2 :=
        optimalCost_le_pCost 2 _
    _ = ENNReal.ofReal M := by
      rw [correctedLocalSweepCoupling_pCost_two]
    _ ≤ ENNReal.ofReal
        (((contractionRate (d + 1) + ε) * |h|) ^ 2) :=
      ENNReal.ofReal_le_ofReal hM
    _ = ENNReal.ofReal
        ((contractionRate (d + 1) + ε) * |h|) ^ 2 := by
      rw [ENNReal.ofReal_pow]
      exact mul_nonneg
        (add_nonneg (contractionRate_nonneg _) hε.le) (abs_nonneg _)

/-- Normalize a nonzero skew generator to Hilbert--Schmidt norm one. -/
def hsNormalizeSkew {N : ℕ} (B : SkewMatrix N) : SkewMatrix N :=
  smulSkewMatrix (hsNorm B.1)⁻¹ B

theorem hsNormSq_hsNormalizeSkew {N : ℕ} (B : SkewMatrix N)
    (hB : hsNorm B.1 ≠ 0) :
    hsNormSq (hsNormalizeSkew B).1 = 1 := by
  rw [hsNormalizeSkew, smulSkewMatrix_coe,
    orthogonalLog_hsNormSq_smul, ← hsNorm_sq]
  field_simp

theorem smul_hsNormalizeSkew {N : ℕ} (B : SkewMatrix N)
    (hB : hsNorm B.1 ≠ 0) :
    smulSkewMatrix (hsNorm B.1) (hsNormalizeSkew B) = B := by
  apply Subtype.ext
  simp only [hsNormalizeSkew, smulSkewMatrix_coe, smul_smul]
  rw [mul_inv_cancel₀ hB, one_smul]

/-- Uniform local estimate for an arbitrary small skew-exponential edge. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_skewExp_local
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) :
    ∀ ε > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
        wasserstein 2
            (correctedComponentSweepPointLaw d (by omega) odd U)
            (correctedComponentSweepPointLaw d (by omega) odd
              (skewExpDetComponent B * U)) ≤
          ENNReal.ofReal
            ((contractionRate (d + 1) + ε) * hsNorm B.1) := by
  intro ε hε
  obtain ⟨δ, hδ, hunit⟩ :=
    correctedComponentSweepPointLaw_wassersteinTwo_unit_uniform_local
      d hd odd ε hε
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
    have hinput : skewExpLeftComponent (hsNormalizeSkew B) (hsNorm B.1) U =
        skewExpDetComponent B * U := by
      unfold skewExpLeftComponent
      rw [smul_hsNormalizeSkew B hBzero]
    simpa only [hinput, abs_of_pos hBpos] using hraw

/-- A product of skew exponentials, bundled in the determinant-one
component. -/
def skewExpProductDetComponent {N : ℕ} (steps : List (SkewMatrix N)) :
    OrthogonalDetComponent N 1 :=
  ⟨skewExpProduct steps, det_skewExpProduct_eq_one steps⟩

@[simp] theorem skewExpProductDetComponent_val {N : ℕ}
    (steps : List (SkewMatrix N)) :
    (skewExpProductDetComponent steps).1 = skewExpProduct steps := rfl

/-- Sum the local exponential-edge estimate along an execution list. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_execution_le
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hlocal : ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
      wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd
            (skewExpDetComponent B * U)) ≤
        ENNReal.ofReal
          ((contractionRate (d + 1) + ε) * hsNorm B.1)) :
    ∀ (exec : List (SkewMatrix (d + 1)))
      (U : OrthogonalDetComponent (d + 1) 1),
      (∀ B ∈ exec, hsNorm B.1 < δ) →
      wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd
            (skewExpProductDetComponent exec.reverse * U)) ≤
        ENNReal.ofReal
          ((contractionRate (d + 1) + ε) * skewExpStepsLength exec) := by
  intro exec
  induction exec with
  | nil =>
      intro U _
      have hunit : skewExpProductDetComponent ([] :
          List (SkewMatrix (d + 1))) * U = U := by
        apply Subtype.ext
        change (1 : OrthogonalMatrix (d + 1)) * U.1 = U.1
        simp
      change wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd
            (skewExpProductDetComponent [] * U)) ≤
        ENNReal.ofReal
          ((contractionRate (d + 1) + ε) * skewExpStepsLength [])
      rw [hunit, wasserstein_self (by norm_num)]
      simp [skewExpStepsLength]
  | cons B rest ih =>
      intro U hsmall
      let U' : OrthogonalDetComponent (d + 1) 1 :=
        skewExpDetComponent B * U
      have hB : hsNorm B.1 < δ := hsmall B (by simp)
      have hrest : ∀ C ∈ rest, hsNorm C.1 < δ := by
        intro C hC
        exact hsmall C (by simp [hC])
      have hfirst := hlocal U B hB
      have htail := ih U' hrest
      have hend : skewExpProductDetComponent (B :: rest).reverse * U =
          skewExpProductDetComponent rest.reverse * U' := by
        apply Subtype.ext
        change skewExpProduct (List.reverse (B :: rest)) * U.1 =
          skewExpProduct rest.reverse * (skewExp B * U.1)
        simp only [List.reverse_cons, skewExpProduct_append,
          skewExpProduct_cons, skewExpProduct_nil, mul_one]
        group
      rw [hend]
      calc
        wasserstein 2
            (correctedComponentSweepPointLaw d (by omega) odd U)
            (correctedComponentSweepPointLaw d (by omega) odd
              (skewExpProductDetComponent rest.reverse * U')) ≤
          wasserstein 2
              (correctedComponentSweepPointLaw d (by omega) odd U)
              (correctedComponentSweepPointLaw d (by omega) odd U') +
            wasserstein 2
              (correctedComponentSweepPointLaw d (by omega) odd U')
              (correctedComponentSweepPointLaw d (by omega) odd
                (skewExpProductDetComponent rest.reverse * U')) :=
          wasserstein_two_triangle
        _ ≤ ENNReal.ofReal
              ((contractionRate (d + 1) + ε) * hsNorm B.1) +
            ENNReal.ofReal
              ((contractionRate (d + 1) + ε) *
                skewExpStepsLength rest) := add_le_add hfirst htail
        _ = ENNReal.ofReal
            ((contractionRate (d + 1) + ε) *
              skewExpStepsLength (B :: rest)) := by
          rw [← ENNReal.ofReal_add]
          · congr 1
            simp only [skewExpStepsLength, List.map_cons, List.sum_cons]
            ring
          · exact mul_nonneg
              (add_nonneg (contractionRate_nonneg _) hε.le)
              (hsNorm_nonneg _)
          · exact mul_nonneg
              (add_nonneg (contractionRate_nonneg _) hε.le)
              (skewExpStepsLength_nonneg _)

/-- For every positive coefficient excess, subdivision of arbitrary
exponential chains gives a global point-law bound. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_global_le_add
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool) (ε : ℝ) (hε : 0 < ε)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    wasserstein 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd V) ≤
      ENNReal.ofReal (contractionRate (d + 1) + ε) * edist U V := by
  obtain ⟨δ, hδ, hlocal⟩ :=
    correctedComponentSweepPointLaw_wassersteinTwo_skewExp_local
      d hd odd ε hε
  have hc : 0 ≤ contractionRate (d + 1) + ε :=
    add_nonneg (contractionRate_nonneg _) hε.le
  have hchain (C : ExpChain U.1 V.1) :
      wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd V) ≤
        ENNReal.ofReal (contractionRate (d + 1) + ε) * C.cost := by
    obtain ⟨k, hkbig⟩ :=
      exists_nat_gt (skewExpStepsLength C.steps / δ)
    have hratio : 0 ≤ skewExpStepsLength C.steps / δ :=
      div_nonneg (skewExpStepsLength_nonneg _) hδ.le
    have hk : 0 < k := by
      exact_mod_cast lt_of_le_of_lt hratio hkbig
    let D := C.subdivide k hk
    have hdiv : skewExpStepsLength C.steps / (k : ℝ) < δ := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < k)).2
      simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hkbig
    have hsteps : ∀ B ∈ D.steps.reverse, hsNorm B.1 < δ := by
      intro B hB
      have hBD : B ∈ D.steps := by simpa using hB
      exact (hsNorm_subdivideSteps_le_div hk C.steps hBD).trans_lt hdiv
    have hsum :=
      correctedComponentSweepPointLaw_wassersteinTwo_execution_le
        d hd odd hε hδ hlocal D.steps.reverse U hsteps
    have hend : skewExpProductDetComponent D.steps * U = V := by
      apply Subtype.ext
      change skewExpProduct D.steps * U.1 = V.1
      exact D.endpoint
    rw [List.reverse_reverse, hend] at hsum
    calc
      wasserstein 2
          (correctedComponentSweepPointLaw d (by omega) odd U)
          (correctedComponentSweepPointLaw d (by omega) odd V) ≤
        ENNReal.ofReal
          ((contractionRate (d + 1) + ε) *
            skewExpStepsLength D.steps.reverse) := hsum
      _ = ENNReal.ofReal (contractionRate (d + 1) + ε) * C.cost := by
        have hrev : skewExpStepsLength D.steps.reverse =
            skewExpStepsLength D.steps := by
          unfold skewExpStepsLength
          rw [List.map_reverse, List.sum_reverse]
        rw [hrev,
          show skewExpStepsLength D.steps = skewExpStepsLength C.steps by
            exact skewExpStepsLength_subdivideSteps hk C.steps,
          ENNReal.ofReal_mul hc, C.cost_eq_ofReal_stepsLength]
  letI : Nonempty (ExpChain U.1 V.1) := component_expChain U V
  let C₀ : ExpChain U.1 V.1 := Classical.choice inferInstance
  calc
    wasserstein 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd V) ≤
      ⨅ C : ExpChain U.1 V.1,
        ENNReal.ofReal (contractionRate (d + 1) + ε) * C.cost :=
      le_iInf hchain
    _ = ENNReal.ofReal (contractionRate (d + 1) + ε) *
        (⨅ C : ExpChain U.1 V.1, C.cost) := by
      rw [ENNReal.mul_iInf (by simp)]
    _ = ENNReal.ofReal (contractionRate (d + 1) + ε) * edist U V := by
      rw [edist_orthogonalDetComponent]
      congr 1
      change (⨅ C : ExpChain U.1 V.1, C.cost) =
        (skewIntrinsicNNDist U.1 V.1 : ENNReal)
      exact (coe_skewIntrinsicNNDist_of_chain C₀).symm

/-- Sharp all-point contraction of either corrected fixed-parity point law. -/
theorem correctedComponentSweepPointLaw_wassersteinTwo_global
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    wasserstein 2
        (correctedComponentSweepPointLaw d (by omega) odd U)
        (correctedComponentSweepPointLaw d (by omega) odd V) ≤
      (contractionRateNNReal (d + 1) : ENNReal) * edist U V := by
  let F : ℝ → ENNReal := fun ε ↦
    ENNReal.ofReal (contractionRate (d + 1) + ε) * edist U V
  have hcont : Continuous F := by
    dsimp only [F]
    exact (ENNReal.continuous_mul_const (edist_ne_top U V)).comp
      (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id))
  have hF : Tendsto F (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (ENNReal.ofReal (contractionRate (d + 1)) * edist U V)) := by
    apply Filter.Tendsto.mono_left _ inf_le_left
    simpa only [ContinuousAt, F, add_zero] using
      hcont.continuousAt (x := (0 : ℝ))
  have hlim : wasserstein 2
      (correctedComponentSweepPointLaw d (by omega) odd U)
      (correctedComponentSweepPointLaw d (by omega) odd V) ≤
      ENNReal.ofReal (contractionRate (d + 1)) * edist U V := by
    apply ge_of_tendsto hF
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact correctedComponentSweepPointLaw_wassersteinTwo_global_le_add
      d hd odd ε hε U V
  have hrate : ENNReal.ofReal (contractionRate (d + 1)) =
      (contractionRateNNReal (d + 1) : ENNReal) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (contractionRate_nonneg _)]
    rfl
  rw [hrate] at hlim
  exact hlim

/-- The corrected fixed-parity Markov kernel contracts arbitrary input laws
in `W₂` by the sharp manuscript factor. -/
theorem correctedComponentSweep_markovKernelAction_wassersteinTwo_le
    (d : ℕ) (hd : 2 ≤ d) (odd : Bool)
    (mu nu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    wasserstein 2
        (markovKernelAction
          (correctedComponentSweepKernel d (by omega) odd) mu)
        (markovKernelAction
          (correctedComponentSweepKernel d (by omega) odd) nu) ≤
      (contractionRateNNReal (d + 1) : ENNReal) *
        wasserstein 2 mu nu := by
  apply wasserstein_markovKernelAction_le
    (correctedComponentSweepKernel d (by omega) odd)
    (continuous_correctedComponentSweepKernel_pointLaw d (by omega) odd)
    (contractionRateNNReal (d + 1))
  intro U V
  simpa only [correctedComponentSweepKernel_pointLaw] using
    correctedComponentSweepPointLaw_wassersteinTwo_global d hd odd U V

/-- Final one-sweep contraction theorem consumed by the global mixing
argument: both corrected parity kernels contract every coupling by
`r_(d+1)^2` in quadratic transport cost. -/
theorem correctedComponentParityCouplingKernel_contracts
    (d : ℕ) (hd : 2 ≤ d) :
    (correctedComponentParityCouplingKernel d (by omega)).Contracts
      (contractionRateNNReal (d + 1)) := by
  intro odd mu nu pi
  rw [correctedComponentParityCouplingKernel_lift_pCost]
  have hw := correctedComponentSweep_markovKernelAction_wassersteinTwo_le
    d hd odd mu nu
  calc
    optimalCost 2
        (markovKernelAction
          (correctedComponentSweepKernel d (by omega) odd) mu)
        (markovKernelAction
          (correctedComponentSweepKernel d (by omega) odd) nu) =
      wasserstein 2
          (markovKernelAction
            (correctedComponentSweepKernel d (by omega) odd) mu)
          (markovKernelAction
            (correctedComponentSweepKernel d (by omega) odd) nu) ^ 2 :=
        (wasserstein_two_pow_two _ _).symm
    _ ≤ ((contractionRateNNReal (d + 1) : ENNReal) *
          wasserstein 2 mu nu) ^ 2 := pow_le_pow_left' hw 2
    _ = (contractionRateNNReal (d + 1) : ENNReal) ^ 2 *
        optimalCost 2 mu nu := by
      rw [mul_pow, wasserstein_two_pow_two]
    _ ≤ (contractionRateNNReal (d + 1) : ENNReal) ^ 2 * pi.pCost 2 :=
      mul_le_mul_of_nonneg_left (optimalCost_le_pCost 2 pi) bot_le

end

end RotationMixing

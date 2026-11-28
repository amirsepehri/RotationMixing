import RotationMixing.MainUpperUnconditional
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# The concrete real Fourier factor

This file formalizes the deterministic Fourier factor used in the
Jones--Osipov--Rokhlin sampler.  Coordinates are zero based in Lean: thus the
entry indexed by `k,l : ZMod d` is the manuscript entry
`d⁻¹/² exp (-2π i (k-1)(l-1)/d)` after translating its one-based indices.
-/

open MeasureTheory
open scoped ComplexConjugate

namespace RotationMixing

noncomputable section

section ComplexDFT

variable (d : ℕ) [NeZero d]

/-- The positive real normalization `d⁻¹/²`, regarded as a complex number. -/
def normalizedDFTScale : ℂ := (Real.sqrt d : ℂ)⁻¹

/-- The manuscript's normalized complex Fourier matrix `T`. -/
def normalizedDFTMatrix : Matrix (ZMod d) (ZMod d) ℂ :=
  fun k l ↦ normalizedDFTScale d * ZMod.stdAddChar (-(l * k))

/-- Entrywise form of the normalized DFT. -/
@[simp] theorem normalizedDFTMatrix_apply (k l : ZMod d) :
    normalizedDFTMatrix d k l =
      (Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (-(l * k)) := rfl

/-- Multiplication by `T` is the normalized mathlib DFT. -/
theorem normalizedDFTMatrix_mulVec (x : ZMod d → ℂ) (k : ZMod d) :
    (normalizedDFTMatrix d).mulVec x k =
      (Real.sqrt d : ℂ)⁻¹ * ZMod.dft x k := by
  simp only [Matrix.mulVec, ZMod.dft_apply, normalizedDFTMatrix_apply,
    dotProduct, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem normalizedDFTScale_sq :
    normalizedDFTScale d * normalizedDFTScale d = (d : ℂ)⁻¹ := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (NeZero.pos d)
  have hsqrt : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 hdpos).ne'
  simp only [normalizedDFTScale]
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt hdpos.le]
  exact map_inv₀ Complex.ofRealHom (d : ℝ)

private theorem star_normalizedDFTScale :
    star (normalizedDFTScale d) = normalizedDFTScale d := by
  simp [normalizedDFTScale]

private theorem star_stdAddChar (a : ZMod d) :
    star (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  change (starRingEnd ℂ) (↑(ZMod.toCircle a)) = ↑(ZMod.toCircle (-a))
  rw [← Circle.coe_inv_eq_conj]
  exact congrArg ((↑) : Circle → ℂ)
    (((ZMod.toCircle : AddChar (ZMod d) Circle).map_neg_eq_inv a).symm)

/-- The normalized DFT is unitary. -/
theorem normalizedDFTMatrix_mem_unitary :
    normalizedDFTMatrix d ∈ Matrix.unitaryGroup (ZMod d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    normalizedDFTMatrix_apply, star_mul, star_normalizedDFTScale,
    star_stdAddChar]
  have hterm (j : ZMod d) :
      (normalizedDFTScale d * ZMod.stdAddChar (-(-(a * j)))) *
          (normalizedDFTScale d * ZMod.stdAddChar (-(b * j))) =
        (d : ℂ)⁻¹ * ZMod.stdAddChar (j * (a - b)) := by
    rw [← normalizedDFTScale_sq d]
    rw [show -(-(a * j)) = a * j by simp]
    rw [show -(b * j) = (-b) * j by ring]
    calc
      (normalizedDFTScale d * ZMod.stdAddChar (a * j)) *
          (normalizedDFTScale d * ZMod.stdAddChar ((-b) * j)) =
          normalizedDFTScale d * normalizedDFTScale d *
            (ZMod.stdAddChar (a * j) * ZMod.stdAddChar ((-b) * j)) := by ring
      _ = normalizedDFTScale d * normalizedDFTScale d *
            ZMod.stdAddChar (a * j + (-b) * j) := by
              rw [AddChar.map_add_eq_mul]
      _ = normalizedDFTScale d * normalizedDFTScale d *
            ZMod.stdAddChar (j * (a - b)) := by congr 2 <;> ring
  have hsum :
      (∑ j : ZMod d,
        ZMod.stdAddChar (-(-(a * j))) * star (Real.sqrt d : ℂ)⁻¹ *
          ((Real.sqrt d : ℂ)⁻¹ * ZMod.stdAddChar (-(b * j)))) =
      ∑ j : ZMod d, (d : ℂ)⁻¹ * ZMod.stdAddChar (j * (a - b)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [show star (Real.sqrt d : ℂ)⁻¹ = normalizedDFTScale d by
      exact star_normalizedDFTScale d]
    change ZMod.stdAddChar (-(-(a * j))) * normalizedDFTScale d *
        (normalizedDFTScale d * ZMod.stdAddChar (-(b * j))) =
      (d : ℂ)⁻¹ * ZMod.stdAddChar (j * (a - b))
    rw [show ZMod.stdAddChar (-(-(a * j))) * normalizedDFTScale d *
          (normalizedDFTScale d * ZMod.stdAddChar (-(b * j))) =
        (normalizedDFTScale d * ZMod.stdAddChar (-(-(a * j)))) *
          (normalizedDFTScale d * ZMod.stdAddChar (-(b * j))) by ring]
    exact hterm j
  rw [hsum]
  rw [← Finset.mul_sum]
  rw [AddChar.sum_mulShift (a - b) (ZMod.isPrimitive_stdAddChar d)]
  by_cases hab : a = b
  · subst b
    simp [NeZero.ne d]
  · have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
    simp [hsub, hab]

/-- The complex determinant of `T` has unit norm. -/
theorem normalizedDFTMatrix_det_mem_unitary :
    Matrix.det (normalizedDFTMatrix d) ∈ unitary ℂ :=
  Matrix.det_of_mem_unitary (normalizedDFTMatrix_mem_unitary d)

end ComplexDFT

section Realification

variable {d : ℕ} [NeZero d]

/-- Restriction of scalars on matrices, written in interleaved real/imaginary
coordinates.  The `2 × 2` block attached to `z` is
`[[re z, -im z], [im z, re z]]`. -/
def realifyComplexMatrix (A : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix (ZMod d × Fin 2) (ZMod d × Fin 2) ℝ :=
  fun i j ↦ Algebra.leftMulMatrix Complex.basisOneI (A i.1 j.1) i.2 j.2

theorem realifyComplexMatrix_apply (A : Matrix (ZMod d) (ZMod d) ℂ)
    (i j : ZMod d) (a b : Fin 2) :
    realifyComplexMatrix A (i, a) (j, b) =
      Algebra.leftMulMatrix Complex.basisOneI (A i j) a b := rfl

/-- The four explicit real blocks of complex multiplication. -/
theorem realifyComplexMatrix_block (A : Matrix (ZMod d) (ZMod d) ℂ)
    (i j : ZMod d) :
    (fun a b : Fin 2 ↦ realifyComplexMatrix A (i, a) (j, b)) =
      !![(A i j).re, -(A i j).im; (A i j).im, (A i j).re] := by
  ext a b
  rw [realifyComplexMatrix_apply, Algebra.leftMulMatrix_complex]

@[simp] theorem realifyComplexMatrix_one :
    realifyComplexMatrix (1 : Matrix (ZMod d) (ZMod d) ℂ) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst j
    fin_cases a <;> fin_cases b <;>
      simp [realifyComplexMatrix, Algebra.leftMulMatrix_complex]
  · fin_cases a <;> fin_cases b <;>
      simp [realifyComplexMatrix, Algebra.leftMulMatrix_complex, hij]

theorem realifyComplexMatrix_mul
    (A B : Matrix (ZMod d) (ZMod d) ℂ) :
    realifyComplexMatrix (A * B) =
      realifyComplexMatrix A * realifyComplexMatrix B := by
  ext ⟨i, a⟩ ⟨k, c⟩
  simp only [realifyComplexMatrix, Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    Algebra.leftMulMatrix Complex.basisOneI (∑ j, A i j * B j k) a c =
        (∑ j, Algebra.leftMulMatrix Complex.basisOneI (A i j * B j k)) a c := by
          rw [map_sum]
    _ = (∑ j, Algebra.leftMulMatrix Complex.basisOneI (A i j) *
          Algebra.leftMulMatrix Complex.basisOneI (B j k)) a c := by
          simp only [map_mul]
    _ = ∑ j, ∑ b,
          Algebra.leftMulMatrix Complex.basisOneI (A i j) a b *
            Algebra.leftMulMatrix Complex.basisOneI (B j k) b c := by
          simp only [Matrix.sum_apply, Matrix.mul_apply]

private theorem leftMulMatrix_conj_transpose (z : ℂ) :
    Algebra.leftMulMatrix Complex.basisOneI (star z) =
      (Algebra.leftMulMatrix Complex.basisOneI z).transpose := by
  rw [Algebra.leftMulMatrix_complex, Algebra.leftMulMatrix_complex]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.transpose_apply, Matrix.of_apply, Complex.conj_re, Complex.conj_im]

theorem realifyComplexMatrix_star (A : Matrix (ZMod d) (ZMod d) ℂ) :
    realifyComplexMatrix (star A) = (realifyComplexMatrix A).transpose := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realifyComplexMatrix, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact congr_fun (congr_fun (leftMulMatrix_conj_transpose (A j i)) a) b

/-- Unitary complex matrices realify to orthogonal real matrices. -/
theorem realifyComplexMatrix_mem_orthogonal
    {A : Matrix (ZMod d) (ZMod d) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (ZMod d) ℂ) :
    realifyComplexMatrix A ∈
      Matrix.orthogonalGroup (ZMod d × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  rw [← realifyComplexMatrix_star, ← realifyComplexMatrix_mul]
  rw [(Matrix.mem_unitaryGroup_iff').mp hA]
  exact realifyComplexMatrix_one

/-- The realification is the matrix of the restriction-of-scalars linear map
in the canonical interleaved basis `e_j, i e_j`. -/
theorem realifyComplexMatrix_eq_toMatrix_restrictScalars
    (A : Matrix (ZMod d) (ZMod d) ℂ) :
    realifyComplexMatrix A =
      LinearMap.toMatrix
        (Complex.basisOneI.smulTower' (Pi.basisFun ℂ (ZMod d)))
        (Complex.basisOneI.smulTower' (Pi.basisFun ℂ (ZMod d)))
        ((A.mulVecLin).restrictScalars ℝ) := by
  rw [LinearMap.restrictScalars_toMatrix]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [realifyComplexMatrix, Matrix.comp_apply]
  rw [show LinearMap.toMatrix (Pi.basisFun ℂ (ZMod d))
        (Pi.basisFun ℂ (ZMod d)) A.mulVecLin = A by
    rw [← Matrix.toLin'_apply', ← Matrix.toLin_eq_toLin',
      LinearMap.toMatrix_toLin]]
  rfl

/-- The real determinant of restriction of scalars is the squared complex
absolute determinant. -/
theorem det_realifyComplexMatrix (A : Matrix (ZMod d) (ZMod d) ℂ) :
    Matrix.det (realifyComplexMatrix A) = Complex.normSq (Matrix.det A) := by
  rw [realifyComplexMatrix_eq_toMatrix_restrictScalars]
  rw [LinearMap.det_toMatrix, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  congr 1
  rw [← LinearMap.det_toMatrix' A.mulVecLin]
  congr 1
  rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']

end Realification

section EvenFourier

variable (d : ℕ) [NeZero d]

/-- The realification of the normalized DFT before replacing the product
index by consecutive coordinates. -/
def normalizedDFTRealProduct :
    Matrix (ZMod d × Fin 2) (ZMod d × Fin 2) ℝ :=
  realifyComplexMatrix (normalizedDFTMatrix d)

theorem normalizedDFTRealProduct_mem_orthogonal :
    normalizedDFTRealProduct d ∈
      Matrix.orthogonalGroup (ZMod d × Fin 2) ℝ :=
  realifyComplexMatrix_mem_orthogonal (normalizedDFTMatrix_mem_unitary d)

@[simp] theorem normalizedDFTRealProduct_det :
    Matrix.det (normalizedDFTRealProduct d) = 1 := by
  rw [normalizedDFTRealProduct, det_realifyComplexMatrix]
  have hdet := normalizedDFTMatrix_det_mem_unitary d
  have hu := Unitary.star_mul_self_of_mem hdet
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  simpa [RCLike.star_def] using hu

/-- Interleaved coordinate numbering: `(k,0)` is the real coordinate of
complex slot `k`, and `(k,1)` is its imaginary coordinate. -/
def fourierPairIndexEquiv : (ZMod d × Fin 2) ≃ Fin (2 * d) :=
  (((ZMod.finEquiv d).toEquiv.symm.prodCongr (Equiv.refl (Fin 2))).trans
    finProdFinEquiv).trans (finCongr (Nat.mul_comm d 2))

/-- The coordinate occupied by component `a` (`0 = re`, `1 = im`) of
complex slot `k`. -/
def fourierRealIndex (k : ZMod d) (a : Fin 2) : Fin (2 * d) :=
  fourierPairIndexEquiv d (k, a)

/-- `F_{2d}=Z⁻¹TZ`, as a real matrix on consecutive interleaved
coordinates. -/
def evenFourierMatrix : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.reindex (fourierPairIndexEquiv d) (fourierPairIndexEquiv d)
    (normalizedDFTRealProduct d)

/-- Exact `2 × 2` block formula for `F_{2d}`. -/
theorem evenFourierMatrix_entry (k l : ZMod d) (a b : Fin 2) :
    evenFourierMatrix d (fourierRealIndex d k a) (fourierRealIndex d l b) =
      Algebra.leftMulMatrix Complex.basisOneI
        (normalizedDFTMatrix d k l) a b := by
  simp [evenFourierMatrix, fourierRealIndex, Matrix.reindex_apply,
    normalizedDFTRealProduct, realifyComplexMatrix]

/-- `F_{2d}` is a real orthogonal matrix. -/
theorem evenFourierMatrix_mem_orthogonal :
    evenFourierMatrix d ∈ Matrix.orthogonalGroup (Fin (2 * d)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have h := (Matrix.mem_orthogonalGroup_iff'
      (ZMod d × Fin 2) ℝ).mp
    (normalizedDFTRealProduct_mem_orthogonal d)
  have hm := congrArg
    (Matrix.reindexAlgEquiv ℝ ℝ (fourierPairIndexEquiv d)) h
  simpa only [evenFourierMatrix, map_mul, map_one,
    Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex] using hm

/-- The manuscript's even-dimensional Fourier factor, bundled in the real
orthogonal group. -/
def evenFourierFactor : OrthogonalMatrix (2 * d) :=
  ⟨evenFourierMatrix d, evenFourierMatrix_mem_orthogonal d⟩

@[simp] theorem evenFourierFactor_coe :
    (evenFourierFactor d : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) =
      evenFourierMatrix d := rfl

/-- The real determinant is `|det_C T|² = 1`; hence `F_{2d} ∈ SO(2d)`. -/
@[simp] theorem evenFourierMatrix_det : Matrix.det (evenFourierMatrix d) = 1 := by
  rw [evenFourierMatrix, Matrix.det_reindex_self]
  exact normalizedDFTRealProduct_det d

@[simp] theorem evenFourierFactor_det :
    Matrix.det (evenFourierFactor d : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ) = 1 :=
  evenFourierMatrix_det d

/-- The interleaved real basis `e_k, i e_k`, numbered consecutively. -/
def interleavedComplexBasis :
    Module.Basis (Fin (2 * d)) ℝ (ZMod d → ℂ) :=
  (Complex.basisOneI.smulTower' (Pi.basisFun ℂ (ZMod d))).reindex
    (fourierPairIndexEquiv d)

/-- The manuscript map `Z`, sending each adjacent real pair to one complex
coordinate. -/
def manuscriptZ : (Fin (2 * d) → ℝ) ≃ₗ[ℝ] (ZMod d → ℂ) :=
  (interleavedComplexBasis d).equivFun.symm

/-- Matrix form of the identity `F_{2d}=Z⁻¹TZ`. -/
theorem evenFourierMatrix_eq_toMatrix_restrictScalars :
    evenFourierMatrix d =
      LinearMap.toMatrix (interleavedComplexBasis d)
        (interleavedComplexBasis d)
        (((normalizedDFTMatrix d).mulVecLin).restrictScalars ℝ) := by
  rw [evenFourierMatrix, normalizedDFTRealProduct,
    realifyComplexMatrix_eq_toMatrix_restrictScalars]
  ext i j
  simp [Matrix.reindex_apply, LinearMap.toMatrix_apply,
    interleavedComplexBasis, Module.Basis.repr_reindex_apply,
    Module.Basis.reindex_apply]

/-- Formula `(Zx)_k=x_{2k}+i x_{2k+1}` in zero-based indexing. -/
theorem manuscriptZ_apply (x : Fin (2 * d) → ℝ) (k : ZMod d) :
    manuscriptZ d x k =
      x (fourierRealIndex d k 0) + x (fourierRealIndex d k 1) * Complex.I := by
  apply Complex.ext
  · change ((interleavedComplexBasis d).equivFun.symm x k).re =
      (x (fourierRealIndex d k 0) +
        x (fourierRealIndex d k 1) * Complex.I).re
    have h := congrFun
      ((interleavedComplexBasis d).equivFun.apply_symm_apply x)
      (fourierRealIndex d k 0)
    simp only [Module.Basis.equivFun_apply] at h
    rw [interleavedComplexBasis, Module.Basis.repr_reindex_apply,
      Module.Basis.smulTower'_repr, Pi.basisFun_repr,
      Complex.coe_basisOneI_repr] at h
    simpa [interleavedComplexBasis, Module.Basis.reindex_apply,
      fourierRealIndex] using h
  · change ((interleavedComplexBasis d).equivFun.symm x k).im =
      (x (fourierRealIndex d k 0) +
        x (fourierRealIndex d k 1) * Complex.I).im
    have h := congrFun
      ((interleavedComplexBasis d).equivFun.apply_symm_apply x)
      (fourierRealIndex d k 1)
    simp only [Module.Basis.equivFun_apply] at h
    rw [interleavedComplexBasis, Module.Basis.repr_reindex_apply,
      Module.Basis.smulTower'_repr, Pi.basisFun_repr,
      Complex.coe_basisOneI_repr] at h
    simpa [interleavedComplexBasis, Module.Basis.reindex_apply,
      fourierRealIndex] using h

private theorem basis_equivFun_symm_toMatrix_mulVec
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (f : V →ₗ[ℝ] V) (x : ι → ℝ) :
    b.equivFun.symm ((LinearMap.toMatrix b b f).mulVec x) =
      f (b.equivFun.symm x) := by
  apply b.equivFun.injective
  rw [b.equivFun.apply_symm_apply]
  have h := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm x)
  have hx := b.equivFun.apply_symm_apply x
  rw [Module.Basis.equivFun_apply] at hx
  rw [hx] at h
  simpa only [Module.Basis.equivFun_apply] using h

/-- Operational form of `F_{2d}=Z⁻¹TZ`: packing after the real matrix is the
same as applying the normalized complex DFT after packing. -/
theorem manuscriptZ_evenFourierMatrix_mulVec (x : Fin (2 * d) → ℝ) :
    manuscriptZ d ((evenFourierMatrix d).mulVec x) =
      (normalizedDFTMatrix d).mulVec (manuscriptZ d x) := by
  rw [evenFourierMatrix_eq_toMatrix_restrictScalars]
  change (interleavedComplexBasis d).equivFun.symm
      ((LinearMap.toMatrix (interleavedComplexBasis d)
        (interleavedComplexBasis d)
        (((normalizedDFTMatrix d).mulVecLin).restrictScalars ℝ)).mulVec x) =
      (((normalizedDFTMatrix d).mulVecLin).restrictScalars ℝ)
        ((interleavedComplexBasis d).equivFun.symm x)
  exact basis_equivFun_symm_toMatrix_mulVec
    (interleavedComplexBasis d)
    (((normalizedDFTMatrix d).mulVecLin).restrictScalars ℝ) x

end EvenFourier

section OddFourier

variable (d : ℕ) [NeZero d]

/-- Block-diagonal extension of `F_{2d}` by the identity on one coordinate. -/
def oddFourierSumMatrix :
    Matrix (Fin (2 * d) ⊕ Fin 1) (Fin (2 * d) ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (evenFourierMatrix d) 0 0 1

/-- The odd-dimensional manuscript factor, on consecutive coordinates. -/
def oddFourierMatrix : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (oddFourierSumMatrix d)

/-- Inclusion of an even Fourier coordinate into the odd-dimensional space. -/
def oddFourierEvenIndex (i : Fin (2 * d)) : Fin (2 * d + 1) :=
  finSumFinEquiv (Sum.inl i)

/-- The extra coordinate fixed by the odd-dimensional extension. -/
def oddFourierExtraIndex : Fin (2 * d + 1) :=
  finSumFinEquiv (Sum.inr (0 : Fin 1))

@[simp] theorem oddFourierExtraIndex_eq_last :
    oddFourierExtraIndex d = Fin.last (2 * d) := by
  apply Fin.ext
  simp [oddFourierExtraIndex, finSumFinEquiv_apply_right]

/-- The upper-left block is exactly `F_{2d}`. -/
@[simp] theorem oddFourierMatrix_even_entry (i j : Fin (2 * d)) :
    oddFourierMatrix d (oddFourierEvenIndex d i) (oddFourierEvenIndex d j) =
      evenFourierMatrix d i j := by
  simp [oddFourierMatrix, oddFourierEvenIndex, Matrix.reindex_apply,
    oddFourierSumMatrix]

/-- The final diagonal entry is one. -/
@[simp] theorem oddFourierMatrix_extra_entry :
    oddFourierMatrix d (oddFourierExtraIndex d) (oddFourierExtraIndex d) = 1 := by
  simp [oddFourierMatrix, oddFourierExtraIndex, Matrix.reindex_apply,
    oddFourierSumMatrix]

/-- There is no coupling from the even block into the fixed coordinate. -/
@[simp] theorem oddFourierMatrix_even_extra (i : Fin (2 * d)) :
    oddFourierMatrix d (oddFourierEvenIndex d i) (oddFourierExtraIndex d) = 0 := by
  simp [oddFourierMatrix, oddFourierEvenIndex, oddFourierExtraIndex,
    Matrix.reindex_apply, oddFourierSumMatrix]

/-- There is no coupling from the fixed coordinate into the even block. -/
@[simp] theorem oddFourierMatrix_extra_even (i : Fin (2 * d)) :
    oddFourierMatrix d (oddFourierExtraIndex d) (oddFourierEvenIndex d i) = 0 := by
  simp [oddFourierMatrix, oddFourierEvenIndex, oddFourierExtraIndex,
    Matrix.reindex_apply, oddFourierSumMatrix]

private theorem oddFourierSumMatrix_mem_orthogonal :
    oddFourierSumMatrix d ∈
      Matrix.orthogonalGroup (Fin (2 * d) ⊕ Fin 1) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have h := (Matrix.mem_orthogonalGroup_iff' (Fin (2 * d)) ℝ).mp
    (evenFourierMatrix_mem_orthogonal d)
  simp [oddFourierSumMatrix, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, h, Matrix.fromBlocks_one]

/-- The fixed-coordinate odd extension is orthogonal. -/
theorem oddFourierMatrix_mem_orthogonal :
    oddFourierMatrix d ∈ Matrix.orthogonalGroup (Fin (2 * d + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have h := (Matrix.mem_orthogonalGroup_iff'
      (Fin (2 * d) ⊕ Fin 1) ℝ).mp (oddFourierSumMatrix_mem_orthogonal d)
  have hm := congrArg
    (Matrix.reindexAlgEquiv ℝ ℝ
      (finSumFinEquiv : (Fin (2 * d) ⊕ Fin 1) ≃ Fin (2 * d + 1))) h
  simpa only [oddFourierMatrix, map_mul, map_one,
    Matrix.coe_reindexAlgEquiv, Matrix.transpose_reindex] using hm

/-- The odd-dimensional Fourier factor, bundled in the orthogonal group. -/
def oddFourierFactor : OrthogonalMatrix (2 * d + 1) :=
  ⟨oddFourierMatrix d, oddFourierMatrix_mem_orthogonal d⟩

@[simp] theorem oddFourierFactor_coe :
    (oddFourierFactor d : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) ℝ) =
      oddFourierMatrix d := rfl

/-- Extending by a fixed coordinate preserves determinant one. -/
@[simp] theorem oddFourierMatrix_det : Matrix.det (oddFourierMatrix d) = 1 := by
  rw [oddFourierMatrix, Matrix.det_reindex_self, oddFourierSumMatrix,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    evenFourierMatrix_det]

@[simp] theorem oddFourierFactor_det :
    Matrix.det
      (oddFourierFactor d : Matrix (Fin (2 * d + 1)) (Fin (2 * d + 1)) ℝ) = 1 :=
  oddFourierMatrix_det d

/-- The odd extension fixes the final coordinate for every input vector. -/
theorem oddFourierMatrix_mulVec_last (x : Fin (2 * d + 1) → ℝ) :
    (oddFourierMatrix d).mulVec x (Fin.last (2 * d)) = x (Fin.last (2 * d)) := by
  have hrow (j : Fin (2 * d + 1)) :
      oddFourierMatrix d (oddFourierExtraIndex d) j =
        if oddFourierExtraIndex d = j then 1 else 0 := by
    obtain ⟨s, rfl⟩ := (finSumFinEquiv :
      (Fin (2 * d) ⊕ Fin 1) ≃ Fin (2 * d + 1)).surjective j
    cases s with
    | inl i =>
        have hne : Fin.natAdd (2 * d) (0 : Fin 1) ≠ Fin.castAdd 1 i := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp [oddFourierExtraIndex, oddFourierEvenIndex,
          oddFourierMatrix, Matrix.reindex_apply, oddFourierSumMatrix, hne]
    | inr i =>
        fin_cases i
        simp [oddFourierExtraIndex, oddFourierMatrix,
          Matrix.reindex_apply, oddFourierSumMatrix]
  have hfix :
      (oddFourierMatrix d).mulVec x (oddFourierExtraIndex d) =
        x (oddFourierExtraIndex d) := by
    rw [Matrix.mulVec, dotProduct]
    calc
      _ = ∑ j, (if oddFourierExtraIndex d = j then 1 else 0) * x j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hrow j]
      _ = x (oddFourierExtraIndex d) := by simp
  simpa only [oddFourierExtraIndex_eq_last] using hfix

end OddFourier

section FourierInsertion

/-- A deterministic insertion sequence which is the identity except at one
specified location.  This is the specialization of the manuscript's arbitrary
sequence `A₀,…,Aₘ` used by the original JOR construction. -/
def singleLocationInsertionSchedule {N m : ℕ}
    (F : OrthogonalMatrix N) (q : Fin (m + 1)) :
    Fin (m + 1) → OrthogonalMatrix N :=
  fun t ↦ if t = q then F else 1

@[simp] theorem singleLocationInsertionSchedule_at {N m : ℕ}
    (F : OrthogonalMatrix N) (q : Fin (m + 1)) :
    singleLocationInsertionSchedule F q q = F := by
  simp [singleLocationInsertionSchedule]

@[simp] theorem singleLocationInsertionSchedule_away {N m : ℕ}
    (F : OrthogonalMatrix N) (q t : Fin (m + 1)) (h : t ≠ q) :
    singleLocationInsertionSchedule F q t = 1 := by
  simp [singleLocationInsertionSchedule, h]

/-- In a run with `M₂` sweeps before Fourier and `M₁` after it, the
manuscript's unique nonidentity insertion is `A_{M₂}`. -/
def manuscriptFourierLocation (M₁ M₂ : ℕ) : Fin (M₁ + M₂ + 1) :=
  ⟨M₂, by omega⟩

@[simp] theorem manuscriptFourierLocation_val (M₁ M₂ : ℕ) :
    (manuscriptFourierLocation M₁ M₂).val = M₂ := rfl

/-- If there are no sweeps before Fourier, its insertion is `A₀`. -/
@[simp] theorem manuscriptFourierLocation_leftEndpoint (M₁ : ℕ) :
    manuscriptFourierLocation M₁ 0 = 0 := by
  apply Fin.ext
  rfl

/-- If there are no sweeps after Fourier, its insertion is `Aₘ`. -/
@[simp] theorem manuscriptFourierLocation_rightEndpoint (M₂ : ℕ) :
    manuscriptFourierLocation 0 M₂ =
      Fin.cast (by omega : M₂ + 1 = 0 + M₂ + 1) (Fin.last M₂) := by
  apply Fin.ext
  simp [manuscriptFourierLocation]

variable (d M₁ M₂ : ℕ) [NeZero d]

/-- The exact even-dimensional insertion schedule of the original sampler:
`A_{M₂}=F_{2d}` and every other `A_t` is the identity. -/
def evenJORFourierSchedule :
    Fin (M₁ + M₂ + 1) → OrthogonalMatrix (2 * d) :=
  singleLocationInsertionSchedule (evenFourierFactor d)
    (manuscriptFourierLocation M₁ M₂)

@[simp] theorem evenJORFourierSchedule_at :
    evenJORFourierSchedule d M₁ M₂
        (manuscriptFourierLocation M₁ M₂) = evenFourierFactor d := by
  simp [evenJORFourierSchedule]

@[simp] theorem evenJORFourierSchedule_away
    (t : Fin (M₁ + M₂ + 1))
    (h : t ≠ manuscriptFourierLocation M₁ M₂) :
    evenJORFourierSchedule d M₁ M₂ t = 1 := by
  simp [evenJORFourierSchedule, h]

/-- The exact odd-dimensional insertion schedule of the original sampler:
`A_{M₂}=F_{2d+1}` and every other `A_t` is the identity. -/
def oddJORFourierSchedule :
    Fin (M₁ + M₂ + 1) → OrthogonalMatrix (2 * d + 1) :=
  singleLocationInsertionSchedule (oddFourierFactor d)
    (manuscriptFourierLocation M₁ M₂)

@[simp] theorem oddJORFourierSchedule_at :
    oddJORFourierSchedule d M₁ M₂
        (manuscriptFourierLocation M₁ M₂) = oddFourierFactor d := by
  simp [oddJORFourierSchedule]

@[simp] theorem oddJORFourierSchedule_away
    (t : Fin (M₁ + M₂ + 1))
    (h : t ≠ manuscriptFourierLocation M₁ M₂) :
    oddJORFourierSchedule d M₁ M₂ t = 1 := by
  simp [oddJORFourierSchedule, h]

/-- The output map for the original single-Fourier-factor sampler in odd
matrix order `2d+1`, with initial matrix `I`. -/
def oddJORProcessOutput
    (omega : ProcessRandomness (2 * d) (M₁ + M₂)) :
    OrthogonalMatrix (2 * d + 1) :=
  processOutput (2 * d) (M₁ + M₂)
    (oddJORFourierSchedule d M₁ M₂) 1 omega

/-- The probability law of the original single-Fourier-factor sampler in odd
matrix order `2d+1`. -/
def oddJORProcessLaw : ProbabilityMeasure (OrthogonalMatrix (2 * d + 1)) :=
  processLaw (2 * d) (M₁ + M₂)
    (oddJORFourierSchedule d M₁ M₂) 1

/-- Definitional bridge to the arbitrary-insertion process law. -/
theorem oddJORProcessLaw_eq_processLaw :
    oddJORProcessLaw d M₁ M₂ =
      processLaw (2 * d) (M₁ + M₂)
        (oddJORFourierSchedule d M₁ M₂) 1 := rfl

/-- The sharp normalized upper bound, specialized to the original JOR
single-location Fourier schedule. -/
theorem oddJOR_normalizedWasserstein_rate_bound
    (hm : 0 < M₁ + M₂) :
    normalizedWasserstein 2 (2 * d + 1) (oddJORProcessLaw d M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (2 * d + 1) *
          contractionRate (2 * d + 1) ^ (M₁ + M₂)) := by
  have hd : 2 ≤ 2 * d := by
    have := NeZero.pos d
    omega
  simpa only [oddJORProcessLaw] using
    sampler_normalized_rate_bound_unconditional
      (2 * d) (M₁ + M₂) hd hm
      (oddJORFourierSchedule d M₁ M₂) 1

/-- All four finite Wasserstein upper estimates from the manuscript, now with
the concrete Fourier factor at its exact JOR location rather than an abstract
arbitrary insertion. -/
theorem oddJOR_manuscript_wasserstein_upper_unconditional
    (hm : 0 < M₁ + M₂) :
    (normalizedWasserstein 2 (2 * d + 1) (oddJORProcessLaw d M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (2 * d + 1) *
            contractionRate (2 * d + 1) ^ (M₁ + M₂)))) ∧
    (min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (2 * d + 1) *
            contractionRate (2 * d + 1) ^ (M₁ + M₂))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp
            (-(M₁ + M₂ : ℝ) / ((2 * d + 1 : ℕ) : ℝ))))) ∧
    (frobeniusWasserstein 2 (2 * d + 1) (oddJORProcessLaw d M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((2 * d + 1) / 2 : ℕ)) *
          contractionRate (2 * d + 1) ^ (M₁ + M₂))) ∧
    (frobeniusWasserstein 2 (2 * d + 1) (oddJORProcessLaw d M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * d + 1 : ℕ) *
          Real.exp
            (-(M₁ + M₂ : ℝ) / ((2 * d + 1 : ℕ) : ℝ)))) := by
  have hd : 2 ≤ 2 * d := by
    have := NeZero.pos d
    omega
  simpa only [oddJORProcessLaw, Nat.cast_add] using
    manuscript_wasserstein_upper_unconditional
      (2 * d) (M₁ + M₂) hd hm
      (oddJORFourierSchedule d M₁ M₂) 1

/-- Even matrix orders are written as `2(r+1)` here so that the sampler's
dimension parameter is definitionally `2r+1`.  This is the output map for the
same exact `A_{M₂}=F_{2(r+1)}` schedule, with initial matrix `I`. -/
def evenJORProcessOutput (r M₁ M₂ : ℕ)
    (omega : ProcessRandomness (2 * r + 1) (M₁ + M₂)) :
    OrthogonalMatrix (2 * (r + 1)) :=
  processOutput (2 * r + 1) (M₁ + M₂)
    (evenJORFourierSchedule (r + 1) M₁ M₂) 1 omega

/-- The probability law of the original single-Fourier-factor sampler in even
matrix order `2(r+1)`. -/
def evenJORProcessLaw (r M₁ M₂ : ℕ) :
    ProbabilityMeasure (OrthogonalMatrix (2 * (r + 1))) :=
  processLaw (2 * r + 1) (M₁ + M₂)
    (evenJORFourierSchedule (r + 1) M₁ M₂) 1

/-- Definitional bridge from the even JOR law to the arbitrary-insertion law. -/
theorem evenJORProcessLaw_eq_processLaw (r M₁ M₂ : ℕ) :
    evenJORProcessLaw r M₁ M₂ =
      processLaw (2 * r + 1) (M₁ + M₂)
        (evenJORFourierSchedule (r + 1) M₁ M₂) 1 := rfl

/-- The sharp normalized upper bound, specialized to the original JOR
single-location Fourier schedule in even order `2(r+1) ≥ 4`. -/
theorem evenJOR_normalizedWasserstein_rate_bound
    (r M₁ M₂ : ℕ) (hr : 0 < r) (hm : 0 < M₁ + M₂) :
    normalizedWasserstein 2 (2 * r + 1 + 1) (evenJORProcessLaw r M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * r + 1 + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (2 * r + 1 + 1) *
          contractionRate (2 * r + 1 + 1) ^ (M₁ + M₂)) := by
  have hd : 2 ≤ 2 * r + 1 := by omega
  simpa only [evenJORProcessLaw] using
    sampler_normalized_rate_bound_unconditional
      (2 * r + 1) (M₁ + M₂) hd hm
      (evenJORFourierSchedule (r + 1) M₁ M₂) 1

/-- All four finite Wasserstein upper estimates from the manuscript,
specialized to the concrete single-location Fourier schedule in even order
`2(r+1) ≥ 4`. -/
theorem evenJOR_manuscript_wasserstein_upper_unconditional
    (r M₁ M₂ : ℕ) (hr : 0 < r) (hm : 0 < M₁ + M₂) :
    (normalizedWasserstein 2 (2 * r + 1 + 1) (evenJORProcessLaw r M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * r + 1 + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (2 * r + 1 + 1) *
            contractionRate (2 * r + 1 + 1) ^ (M₁ + M₂)))) ∧
    (min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (2 * r + 1 + 1) *
            contractionRate (2 * r + 1 + 1) ^ (M₁ + M₂))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp
            (-(M₁ + M₂ : ℝ) / ((2 * r + 1 + 1 : ℕ) : ℝ))))) ∧
    (frobeniusWasserstein 2 (2 * r + 1 + 1) (evenJORProcessLaw r M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * r + 1 + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((2 * r + 1 + 1) / 2 : ℕ)) *
          contractionRate (2 * r + 1 + 1) ^ (M₁ + M₂))) ∧
    (frobeniusWasserstein 2 (2 * r + 1 + 1) (evenJORProcessLaw r M₁ M₂)
        (haarProbability (OrthogonalMatrix (2 * r + 1 + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * r + 1 + 1 : ℕ) *
          Real.exp
            (-(M₁ + M₂ : ℝ) / ((2 * r + 1 + 1 : ℕ) : ℝ)))) := by
  have hd : 2 ≤ 2 * r + 1 := by omega
  simpa only [evenJORProcessLaw, Nat.cast_add] using
    manuscript_wasserstein_upper_unconditional
      (2 * r + 1) (M₁ + M₂) hd hm
      (evenJORFourierSchedule (r + 1) M₁ M₂) 1

end FourierInsertion

end

end RotationMixing

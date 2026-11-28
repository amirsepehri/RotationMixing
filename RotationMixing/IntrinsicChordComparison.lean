import RotationMixing.OrthogonalLog

/-!
# Intrinsic distance versus the Hilbert--Schmidt chord

This file proves the chord--intrinsic comparison used in the manuscript.  The
intrinsic metric in the development uses the half-Hilbert--Schmidt norm on
skew generators, so the manuscript's Hilbert--Schmidt Riemannian distance is
`sqrt 2` times `skewIntrinsicNNDist`.
-/

open Matrix
open scoped BigOperators Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-- The manuscript's Hilbert--Schmidt intrinsic distance.  This definition is
intended for endpoints in one determinant component; there an exponential
chain exists and `skewIntrinsicNNDist` is the genuine intrinsic distance. -/
def hilbertSchmidtIntrinsicDistance {n : ℕ}
    (U V : OrthogonalMatrix n) : ℝ :=
  Real.sqrt 2 * (skewIntrinsicNNDist U V : ℝ)

/-- Frobenius chord energy from an orthogonal matrix to the identity, written
in terms of its trace. -/
theorem frobeniusSq_orthogonal_sub_one_eq_trace {n : ℕ}
    (U : OrthogonalMatrix n) :
    frobeniusSq (U.1 - 1) = 2 * (n : ℝ) - 2 * Matrix.trace U.1 := by
  rw [frobeniusSq, Matrix.transpose_sub]
  simp only [Matrix.transpose_one, sub_mul, mul_sub, one_mul, mul_one]
  rw [(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2]
  simp only [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_transpose,
    Fintype.card_fin]
  ring

/-- Jordan's inequality in the squared form needed for principal rotation
angles. -/
theorem principalAngle_sq_le_pi_sq_mul_one_sub_cos_div_two
    {a : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) :
    a ^ 2 ≤ Real.pi ^ 2 * ((1 - Real.cos a) / 2) := by
  have hx0 : 0 ≤ a / 2 := by positivity
  have hxpi : a / 2 ≤ Real.pi / 2 := by linarith
  have hj := Real.mul_le_sin hx0 hxpi
  have hsin0 : 0 ≤ Real.sin (a / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hxpi.trans (by linarith [Real.pi_pos]))
  have ha_le : a ≤ Real.pi * Real.sin (a / 2) := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    calc
      a = Real.pi * ((2 / Real.pi) * (a / 2)) := by field_simp
      _ ≤ Real.pi * Real.sin (a / 2) :=
        mul_le_mul_of_nonneg_left hj Real.pi_nonneg
  have hsquare : a ^ 2 ≤ (Real.pi * Real.sin (a / 2)) ^ 2 :=
    (sq_le_sq₀ ha0 (mul_nonneg Real.pi_nonneg hsin0)).2 ha_le
  rw [mul_pow, Real.sin_sq_eq_half_sub] at hsquare
  rw [show 2 * (a / 2) = a by ring] at hsquare
  nlinarith

/-- The principal angle attached to a symmetric-part block has cosine equal
to the block eigenvalue. -/
theorem cos_isometrySpectralBlockAngle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    Real.cos (isometrySpectralBlockAngle e mu) = (mu : ℝ) := by
  unfold isometrySpectralBlockAngle
  split_ifs with hneg hone
  · simp [hneg]
  · simp [hone]
  · exact Real.cos_arccos
      (symmetricPart_eigenvalueSubtype_mem_Icc e mu).1
      (symmetricPart_eigenvalueSubtype_mem_Icc e mu).2

/-- Spectral-block form of the sharp chord--arc inequality. -/
theorem isometrySpectralBlockAngle_sq_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    (isometrySpectralBlockAngle e mu) ^ 2 ≤
      Real.pi ^ 2 * ((1 - (mu : ℝ)) / 2) := by
  have h := principalAngle_sq_le_pi_sq_mul_one_sub_cos_div_two
    (isometrySpectralBlockAngle_mem_Icc e mu).1
    (isometrySpectralBlockAngle_mem_Icc e mu).2
  rwa [cos_isometrySpectralBlockAngle e mu] at h

/-- The trace of the symmetric part of a real isometry is the trace of the
isometry itself. -/
theorem trace_isometrySymmetricPart_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E) :
    LinearMap.trace ℝ E (isometrySymmetricPart e) =
      LinearMap.trace ℝ E e.toLinearEquiv.toLinearMap := by
  let B := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ B, LinearMap.trace_eq_sum_inner _ B]
  apply Finset.sum_congr rfl
  intro i hi
  change inner ℝ (B i) ((2 : ℝ)⁻¹ • (e (B i) + e.symm (B i))) =
    inner ℝ (B i) (e (B i))
  rw [inner_smul_right, inner_add_right, ← inner_isometry_apply]
  rw [real_inner_comm (e (B i)) (B i)]
  ring

/-- Trace of the symmetric part, grouped by its distinct eigenspaces. -/
theorem trace_isometrySymmetricPart_eq_sum_eigenblocks
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E) :
    LinearMap.trace ℝ E (isometrySymmetricPart e) =
      ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (mu : ℝ) *
          (Module.finrank ℝ
            (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) : ℝ) := by
  let S := isometrySymmetricPart e
  let q := (isometrySymmetricPart_isSymmetric e).diagonalization
  let L : (mu : Module.End.Eigenvalues S) →
      Module.End.eigenspace S (mu : ℝ) →L[ℝ]
        Module.End.eigenspace S (mu : ℝ) :=
    fun mu ↦ (mu : ℝ) • ContinuousLinearMap.id ℝ _
  let D := piLpBlockDiagonal L
  have hSD : S.toContinuousLinearMap =
      continuousLinearEquivConj q.toContinuousLinearEquiv D := by
    apply ContinuousLinearMap.ext
    intro x
    change S x = q.symm (D (q x))
    apply q.injective
    rw [q.apply_symm_apply]
    apply PiLp.ext
    intro mu
    change q (S x) mu = (mu : ℝ) • q x mu
    exact (isometrySymmetricPart_isSymmetric e).diagonalization_apply_self_apply x mu
  change LinearMap.trace ℝ E S =
    ∑ mu : Module.End.Eigenvalues S,
      (mu : ℝ) *
        (Module.finrank ℝ (Module.End.eigenspace S (mu : ℝ)) : ℝ)
  have hSDlin : S =
      (continuousLinearEquivConj q.toContinuousLinearEquiv D).toLinearMap :=
    congrArg (fun f : E →L[ℝ] E ↦ f.toLinearMap) hSD
  calc
    LinearMap.trace ℝ E S = LinearMap.trace ℝ E
        (continuousLinearEquivConj q.toContinuousLinearEquiv D).toLinearMap := by
          rw [hSDlin]
    _ = LinearMap.trace ℝ _ D.toLinearMap := by
      change LinearMap.trace ℝ E
          (q.symm.toLinearEquiv.conj D.toLinearMap) = _
      exact LinearMap.trace_conj' D.toLinearMap q.symm.toLinearEquiv
    _ = ∑ mu, LinearMap.trace ℝ _ (L mu).toLinearMap :=
      trace_piLpBlockDiagonal L
    _ = ∑ mu : Module.End.Eigenvalues S,
        (mu : ℝ) *
          (Module.finrank ℝ (Module.End.eigenspace S (mu : ℝ)) : ℝ) := by
      apply Finset.sum_congr rfl
      intro mu hmu
      change LinearMap.trace ℝ _
        ((mu : ℝ) • (LinearMap.id :
          Module.End.eigenspace S (mu : ℝ) →ₗ[ℝ]
            Module.End.eigenspace S (mu : ℝ))) = _
      rw [map_smul, LinearMap.trace_id]
      simp [smul_eq_mul]

/-- The distinct eigenspaces in the symmetric-part decomposition account for
the whole ambient dimension. -/
theorem sum_finrank_isometrySymmetricPart_eigenspaces
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E) :
    (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
      Module.finrank ℝ
        (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))) =
      Module.finrank ℝ E := by
  let d := fun mu : Module.End.Eigenvalues (isometrySymmetricPart e) ↦
    Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))
  let q := (isometrySymmetricPart_isSymmetric e).diagonalization
  calc
    (∑ mu, d mu) = Module.finrank ℝ
        ((mu : Module.End.Eigenvalues (isometrySymmetricPart e)) →
          Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) := by
      rw [Module.finrank_pi_fintype]
    _ = Module.finrank ℝ (PiLp 2
        (fun mu : Module.End.Eigenvalues (isometrySymmetricPart e) ↦
          Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))) :=
      (LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ
        ((mu : Module.End.Eigenvalues (isometrySymmetricPart e)) →
          Module.End.eigenspace
            (isometrySymmetricPart e) (mu : ℝ)))).symm
    _ = Module.finrank ℝ E := (LinearEquiv.finrank_eq q.toLinearEquiv).symm

/-- Away from the fixed (`mu = 1`) block, twice the stored half-dimension is
the actual block dimension. -/
theorem two_mul_isometrySpectralBlockHalfDim_eq_finrank_of_ne_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e))
    (hone : (mu : ℝ) ≠ 1) :
    2 * isometrySpectralBlockHalfDim e mu =
      Module.finrank ℝ
        (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) := by
  have heven := isometrySpectralBlock_finrank_even_of_ne_one e hdet mu hone
  rcases heven with ⟨r, hr⟩
  have hdiv : Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) / 2 = r := by
    omega
  simp only [isometrySpectralBlockHalfDim, hone, ↓reduceIte]
  rw [hdiv, hr]
  omega

/-- Real-valued weighted version of the half-dimension identity; the fixed
block vanishes because its chord weight is zero. -/
theorem one_sub_mul_finrank_eq_two_mul_isometrySpectralBlockHalfDim
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (mu : Module.End.Eigenvalues (isometrySymmetricPart e)) :
    (1 - (mu : ℝ)) *
        (Module.finrank ℝ
          (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ)) : ℝ) =
      2 * (1 - (mu : ℝ)) *
        (isometrySpectralBlockHalfDim e mu : ℝ) := by
  by_cases hone : (mu : ℝ) = 1
  · simp [hone]
  · have hdim :=
      two_mul_isometrySpectralBlockHalfDim_eq_finrank_of_ne_one e hdet mu hone
    have hdimR := congrArg (fun k : ℕ ↦ (k : ℝ)) hdim
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hdimR
    rw [← hdimR]
    ring

/-- Exact half-Hilbert--Schmidt energy of the assembled principal logarithm,
grouped by principal rotation angle. -/
theorem isometrySpectralLog_trace_energy_eq_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (e : E ≃ₗᵢ[ℝ] E)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1) :
    -(1 / 2 : ℝ) * LinearMap.trace ℝ E
        ((isometrySpectralLogCLM e hdet *
          isometrySpectralLogCLM e hdet).toLinearMap) =
      ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (isometrySpectralBlockAngle e mu) ^ 2 *
          (isometrySpectralBlockHalfDim e mu : ℝ) := by
  rw [trace_isometrySpectralLog_sq e hdet, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mu hmu
  exact isometrySpectralBlock_trace_energy_eq e hdet mu

/-- The linear trace of the Euclidean isometry represented by an orthogonal
matrix is the ordinary matrix trace. -/
theorem trace_orthogonalMatrixLinearIsometryEquiv {n : ℕ}
    (U : OrthogonalMatrix n) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (orthogonalMatrixLinearIsometryEquiv U).toLinearEquiv.toLinearMap =
      Matrix.trace U.1 := by
  have he :
      (orthogonalMatrixLinearIsometryEquiv U).toLinearEquiv.toLinearMap =
        U.1.toEuclideanLin := rfl
  rw [he, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

/-- Exact spectral-block formula for the squared half-Hilbert--Schmidt norm
of the principal matrix logarithm. -/
theorem orthogonalMatrixSpectralLog_hsNormSq_eq_sum {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    hsNormSq (orthogonalMatrixSpectralLog U hdet) =
      ∑ mu : Module.End.Eigenvalues
          (isometrySymmetricPart (orthogonalMatrixLinearIsometryEquiv U)),
        (isometrySpectralBlockAngle
          (orthogonalMatrixLinearIsometryEquiv U) mu) ^ 2 *
          (isometrySpectralBlockHalfDim
            (orthogonalMatrixLinearIsometryEquiv U) mu : ℝ) := by
  let e := orthogonalMatrixLinearIsometryEquiv U
  let hd : LinearMap.det e.toLinearEquiv.toLinearMap = 1 :=
    det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet
  let L := isometrySpectralLogCLM e hd
  let A := orthogonalMatrixSpectralLog U hdet
  have hLA : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A = L :=
    toEuclideanCLM_orthogonalMatrixSpectralLog U hdet
  have hlin : A.toEuclideanLin = L.toLinearMap := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, hLA]
  rw [hsNormSq_eq_neg_half_trace_toEuclideanLin_sq A
    (orthogonalMatrixSpectralLog_skew U hdet), hlin]
  rw [← ContinuousLinearMap.toLinearMap_mul]
  simpa only [e, hd, L] using isometrySpectralLog_trace_energy_eq_sum e hd

/-- Exact spectral-block formula for the squared Frobenius chord from a
determinant-one orthogonal matrix to the identity. -/
theorem frobeniusSq_sub_one_eq_four_mul_sum_spectralBlockHalfDim {n : ℕ}
    (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    frobeniusSq (U.1 - 1) =
      4 * ∑ mu : Module.End.Eigenvalues
          (isometrySymmetricPart (orthogonalMatrixLinearIsometryEquiv U)),
        (1 - (mu : ℝ)) *
          (isometrySpectralBlockHalfDim
            (orthogonalMatrixLinearIsometryEquiv U) mu : ℝ) := by
  let e := orthogonalMatrixLinearIsometryEquiv U
  let hd : LinearMap.det e.toLinearEquiv.toLinearMap = 1 :=
    det_orthogonalMatrixLinearIsometryEquiv U |>.trans hdet
  let blockDim := fun mu : Module.End.Eigenvalues (isometrySymmetricPart e) ↦
    Module.finrank ℝ
      (Module.End.eigenspace (isometrySymmetricPart e) (mu : ℝ))
  have htrace : Matrix.trace U.1 =
      ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (mu : ℝ) * (blockDim mu : ℝ) := by
    calc
      Matrix.trace U.1 = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          e.toLinearEquiv.toLinearMap :=
        (trace_orthogonalMatrixLinearIsometryEquiv U).symm
      _ = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (isometrySymmetricPart e) := (trace_isometrySymmetricPart_eq e).symm
      _ = ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (mu : ℝ) * (blockDim mu : ℝ) :=
        trace_isometrySymmetricPart_eq_sum_eigenblocks e
  have hdim : (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
      (blockDim mu : ℝ)) = (n : ℝ) := by
    have hdimNat := sum_finrank_isometrySymmetricPart_eigenspaces e
    have hdimReal := congrArg (fun k : ℕ ↦ (k : ℝ)) hdimNat
    simpa only [Nat.cast_sum, finrank_euclideanSpace_fin, blockDim] using hdimReal
  have hweighted :
      (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (1 - (mu : ℝ)) * (blockDim mu : ℝ)) =
      2 * ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (1 - (mu : ℝ)) * (isometrySpectralBlockHalfDim e mu : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mu hmu
    simpa only [blockDim, mul_assoc] using
      one_sub_mul_finrank_eq_two_mul_isometrySpectralBlockHalfDim e hd mu
  have hdiff :
      (n : ℝ) - ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (mu : ℝ) * (blockDim mu : ℝ) =
        ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (1 - (mu : ℝ)) * (blockDim mu : ℝ) := by
    calc
      (n : ℝ) - ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (mu : ℝ) * (blockDim mu : ℝ) =
          (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
            (blockDim mu : ℝ)) -
            ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
              (mu : ℝ) * (blockDim mu : ℝ) := by rw [hdim]
      _ = ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          ((blockDim mu : ℝ) - (mu : ℝ) * (blockDim mu : ℝ)) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (1 - (mu : ℝ)) * (blockDim mu : ℝ) := by
        apply Finset.sum_congr rfl
        intro mu hmu
        ring
  rw [frobeniusSq_orthogonal_sub_one_eq_trace, htrace]
  change 2 * (n : ℝ) - 2 *
      (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (mu : ℝ) * (blockDim mu : ℝ)) = _
  calc
    2 * (n : ℝ) - 2 *
          (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
            (mu : ℝ) * (blockDim mu : ℝ)) =
        2 * ((n : ℝ) -
          ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
            (mu : ℝ) * (blockDim mu : ℝ)) := by ring
    _ = 2 * ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (1 - (mu : ℝ)) * (blockDim mu : ℝ) := by
      rw [hdiff]
    _ = 2 * (2 * ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (1 - (mu : ℝ)) *
          (isometrySpectralBlockHalfDim e mu : ℝ)) := by rw [hweighted]
    _ = 4 * ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (1 - (mu : ℝ)) *
          (isometrySpectralBlockHalfDim e mu : ℝ) := by ring

/-- The principal logarithm costs at most `pi / (2 sqrt 2)` times the
Frobenius chord.  This squared form carries the exact sharp universal
constant without divisions by square roots. -/
theorem orthogonalMatrixSpectralLog_hsNormSq_le_pi_sq_div_eight_mul_frobeniusSq
    {n : ℕ} (U : OrthogonalMatrix n) (hdet : U.1.det = 1) :
    hsNormSq (orthogonalMatrixSpectralLog U hdet) ≤
      (Real.pi ^ 2 / 8) * frobeniusSq (U.1 - 1) := by
  let e := orthogonalMatrixLinearIsometryEquiv U
  rw [orthogonalMatrixSpectralLog_hsNormSq_eq_sum U hdet,
    frobeniusSq_sub_one_eq_four_mul_sum_spectralBlockHalfDim U hdet]
  calc
    (∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (isometrySpectralBlockAngle e mu) ^ 2 *
          (isometrySpectralBlockHalfDim e mu : ℝ)) ≤
      ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
        (Real.pi ^ 2 * ((1 - (mu : ℝ)) / 2)) *
          (isometrySpectralBlockHalfDim e mu : ℝ) := by
      apply Finset.sum_le_sum
      intro mu hmu
      exact mul_le_mul_of_nonneg_right (isometrySpectralBlockAngle_sq_le e mu)
        (by positivity)
    _ = (Real.pi ^ 2 / 2) *
        ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (1 - (mu : ℝ)) *
            (isometrySpectralBlockHalfDim e mu : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro mu hmu
      ring
    _ = (Real.pi ^ 2 / 8) *
        (4 * ∑ mu : Module.End.Eigenvalues (isometrySymmetricPart e),
          (1 - (mu : ℝ)) *
            (isometrySpectralBlockHalfDim e mu : ℝ)) := by ring

/-- On one determinant component, the squared intrinsic distance is bounded
by the principal-log energy, hence by one eighth of `pi^2` times the squared
Frobenius chord. -/
theorem skewIntrinsicNNDist_sq_le_pi_sq_div_eight_mul_frobeniusDistance_sq_of_det_eq
    {n : ℕ} (U V : OrthogonalMatrix n) (hdet : U.1.det = V.1.det) :
    (skewIntrinsicNNDist U V : ℝ) ^ 2 ≤
      (Real.pi ^ 2 / 8) * frobeniusDistance U V ^ 2 := by
  let R : OrthogonalMatrix n := V * U⁻¹
  have hUorth : U.1.transpose * U.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2
  have hUdet_sq : U.1.det * U.1.det = 1 := by
    have h := congrArg Matrix.det hUorth
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h
  have hRdet : R.1.det = 1 := by
    change (V.1 * U.1.transpose).det = 1
    rw [Matrix.det_mul, Matrix.det_transpose, ← hdet]
    exact hUdet_sq
  let A : SkewMatrix n :=
    ⟨orthogonalMatrixSpectralLog R hRdet,
      orthogonalMatrixSpectralLog_skew R hRdet⟩
  have hAexp : skewExp A * U = V := by
    apply Subtype.ext
    change NormedSpace.exp (orthogonalMatrixSpectralLog R hRdet) * U.1 = V.1
    rw [exp_orthogonalMatrixSpectralLog R hRdet]
    change (V.1 * U.1.transpose) * U.1 = V.1
    rw [Matrix.mul_assoc, hUorth, Matrix.mul_one]
  have hdistNN := skewIntrinsicNNDist_skewExp_mul_le A U
  rw [hAexp] at hdistNN
  have hdist : (skewIntrinsicNNDist U V : ℝ) ≤ hsNorm A.1 := by
    exact_mod_cast hdistNN
  have hdistSq : (skewIntrinsicNNDist U V : ℝ) ^ 2 ≤ hsNormSq A.1 := by
    rw [← hsNorm_sq]
    exact (sq_le_sq₀ (by positivity) (hsNorm_nonneg _)).2 hdist
  have henergy : hsNormSq A.1 ≤
      (Real.pi ^ 2 / 8) * frobeniusSq (R.1 - 1) :=
    orthogonalMatrixSpectralLog_hsNormSq_le_pi_sq_div_eight_mul_frobeniusSq
      R hRdet
  have hRdist : frobeniusDistance R 1 = frobeniusDistance U V := by
    calc
      frobeniusDistance R 1 =
          frobeniusDistance (V * U⁻¹) (U * U⁻¹) := by simp [R]
      _ = frobeniusDistance V U := frobeniusDistance_mul_right V U U⁻¹
      _ = frobeniusDistance U V := frobeniusDistance_comm V U
  have hfrob : frobeniusSq (R.1 - 1) = frobeniusDistance U V ^ 2 := by
    calc
      frobeniusSq (R.1 - 1) = frobeniusDistance R 1 ^ 2 := by
        rw [frobeniusDistance, frobenius_norm_sq]
        simp
      _ = frobeniusDistance U V ^ 2 := by rw [hRdist]
  exact hdistSq.trans (henergy.trans_eq (by rw [hfrob]))

/-- The Frobenius chord is no longer than the manuscript's intrinsic
Hilbert--Schmidt distance. -/
theorem frobeniusDistance_le_hilbertSchmidtIntrinsicDistance_of_det_eq
    {n : ℕ} (U V : OrthogonalMatrix n) (hdet : U.1.det = V.1.det) :
    frobeniusDistance U V ≤ hilbertSchmidtIntrinsicDistance U V := by
  unfold hilbertSchmidtIntrinsicDistance
  exact frobeniusDistance_le_sqrtTwo_mul_skewIntrinsicNNDist_of_chain
    (Classical.choice (exists_expChain_of_det_eq U V hdet))

/-- The exact converse chord--arc estimate: on a determinant component the
Hilbert--Schmidt intrinsic distance is at most `pi / 2` times the Frobenius
chord. -/
theorem hilbertSchmidtIntrinsicDistance_le_pi_div_two_mul_frobeniusDistance_of_det_eq
    {n : ℕ} (U V : OrthogonalMatrix n) (hdet : U.1.det = V.1.det) :
    hilbertSchmidtIntrinsicDistance U V ≤
      (Real.pi / 2) * frobeniusDistance U V := by
  apply (sq_le_sq₀ (by
      exact mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    (mul_nonneg (by positivity) (frobeniusDistance_nonneg U V))).mp
  have hcore :=
    skewIntrinsicNNDist_sq_le_pi_sq_div_eight_mul_frobeniusDistance_sq_of_det_eq
      U V hdet
  unfold hilbertSchmidtIntrinsicDistance
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

/-- **Hilbert--Schmidt chord comparison (manuscript equation).**  For two
orthogonal matrices in the same determinant component,
`d_F ≤ D_HS ≤ (pi/2) d_F`. -/
theorem hilbertSchmidtIntrinsicDistance_chord_comparison_of_det_eq
    {n : ℕ} (U V : OrthogonalMatrix n) (hdet : U.1.det = V.1.det) :
    frobeniusDistance U V ≤ hilbertSchmidtIntrinsicDistance U V ∧
      hilbertSchmidtIntrinsicDistance U V ≤
        (Real.pi / 2) * frobeniusDistance U V := by
  exact ⟨frobeniusDistance_le_hilbertSchmidtIntrinsicDistance_of_det_eq U V hdet,
    hilbertSchmidtIntrinsicDistance_le_pi_div_two_mul_frobeniusDistance_of_det_eq
      U V hdet⟩

end

end RotationMixing

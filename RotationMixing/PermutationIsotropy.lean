import RotationMixing.Frame

/-!
# Covariance recursion and permutation isotropy

This file formalizes the averaging arguments in Lemmas 3.2 and 3.3 of the
rotation mixing manuscript.  Finite expectations use mathlib's `Finset.expect`.
-/

namespace RotationMixing

open Matrix
open scoped BigOperators

noncomputable section

/-- Uniform averaging over a finite transitive group orbit gives uniform averaging
over the whole finite space. -/
theorem expect_group_orbit_eq {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Fintype X] [MulAction.IsPretransitive G X]
    (f : X → ℝ) (x : X) :
    (𝔼 g : G, f (g • x)) = 𝔼 y : X, f y := by
  let _ : Nonempty X := ⟨x⟩
  let orbitMean : X → ℝ := fun y ↦ 𝔼 g : G, f (g • y)
  have orbitMean_eq (y : X) : orbitMean x = orbitMean y := by
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq G y x
    apply Fintype.expect_equiv (Equiv.mulRight a)
    intro g
    change f (g • x) = f ((g * a) • y)
    rw [mul_smul, ha]
  calc
    orbitMean x = 𝔼 y : X, orbitMean x := (Fintype.expect_const _).symm
    _ = 𝔼 y : X, orbitMean y := by
      apply Finset.expect_congr rfl
      intro y _
      exact orbitMean_eq y
    _ = 𝔼 g : G, 𝔼 y : X, f (g • y) := by
      rw [Finset.expect_comm]
    _ = 𝔼 g : G, 𝔼 y : X, f y := by
      apply Finset.expect_congr rfl
      intro g _
      apply Fintype.expect_equiv (MulAction.toPerm g)
      intro y
      rfl
    _ = 𝔼 y : X, f y := Fintype.expect_const _

/-- Conjugation by the permutation matrix associated with `sigma`. -/
def permuteConjugate {n : ℕ} (sigma : Equiv.Perm (Fin n)) (A : Mat n) : Mat n :=
  sigma.permMatrix ℝ * A * (sigma.permMatrix ℝ)ᵀ

@[simp]
theorem permuteConjugate_apply {n : ℕ} (sigma : Equiv.Perm (Fin n))
    (A : Mat n) (i j : Fin n) :
    permuteConjugate sigma A i j = A (sigma i) (sigma j) := by
  simp [permuteConjugate, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Conjugating a skew matrix by a permutation preserves skew-symmetry. -/
theorem permuteConjugate_transpose {n : ℕ} (sigma : Equiv.Perm (Fin n))
    (A : Mat n) (hA : Aᵀ = -A) :
    (permuteConjugate sigma A)ᵀ = -permuteConjugate sigma A := by
  ext i j
  rw [Matrix.transpose_apply, permuteConjugate_apply]
  rw [show (-permuteConjugate sigma A) i j = -permuteConjugate sigma A i j by rfl,
    permuteConjugate_apply]
  have h := congrFun₂ hA (sigma j) (sigma i)
  change A (sigma i) (sigma j) = -A (sigma j) (sigma i) at h
  linarith

/-! ## Diagonal covariance recursion -/

/-- Factorization of a product under the uniform law on a product type. -/
theorem expect_independent_mul {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    (f : Ω → ℝ) (g : Θ → ℝ) :
    (𝔼 omega : Ω, 𝔼 theta : Θ, g theta * f omega) =
      (𝔼 theta : Θ, g theta) * (𝔼 omega : Ω, f omega) := by
  rw [Finset.expect_comm]
  exact (Fintype.expect_mul_expect g f).symm

/-- Uniform second moment of two coordinates of a finite family of vectors. -/
def covariance {Ω : Type*} [Fintype Ω] {n : ℕ} (u : Ω → Fin n → ℝ)
    (a b : Fin n) : ℝ :=
  𝔼 omega : Ω, u omega a * u omega b

/-- Add a new rotation-plane direction to a prefix vector.  The signs match
`u_next = -sin(theta) u + cos(theta) e_p` in the manuscript. -/
def covarianceUpdate {Ω Θ : Type*} {n : ℕ} (u : Ω → Fin n → ℝ)
    (s c : Θ → ℝ) (p : Fin n) (z : Ω × Θ) : Fin n → ℝ :=
  (-s z.2) • u z.1 + c z.2 • stdBasis p

/-- Exact covariance recurrence for an independent new angle. -/
theorem covariance_update {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    [Nonempty Ω] [Nonempty Θ] {n : ℕ}
    (u : Ω → Fin n → ℝ) (s c : Θ → ℝ) (p a b : Fin n) :
    covariance (covarianceUpdate u s c p) a b =
      (𝔼 theta : Θ, (s theta) ^ 2) * covariance u a b -
        (𝔼 theta : Θ, s theta * c theta) *
          ((𝔼 omega : Ω, u omega a) * stdBasis p b +
            (𝔼 omega : Ω, u omega b) * stdBasis p a) +
        (𝔼 theta : Θ, (c theta) ^ 2) * (stdBasis p a * stdBasis p b) := by
  rw [covariance, ← Finset.univ_product_univ, Finset.expect_product]
  simp only [covarianceUpdate, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [show
      ((-s _ * u _ a + c _ * stdBasis p a) *
        (-s _ * u _ b + c _ * stdBasis p b)) =
        s _ ^ 2 * (u _ a * u _ b) -
          (s _ * c _) * (u _ a * stdBasis p b + u _ b * stdBasis p a) +
          c _ ^ 2 * (stdBasis p a * stdBasis p b) by ring]
  simp_rw [Finset.expect_add_distrib, Finset.expect_sub_distrib]
  simp_rw [expect_independent_mul]
  rw [Finset.expect_add_distrib]
  simp_rw [← Finset.expect_mul]
  rw [Fintype.expect_const]
  simp only [covariance]

/-- A vector family has diagonal covariance when distinct coordinate products have mean zero. -/
def HasDiagonalCovariance {Ω : Type*} [Fintype Ω] {n : ℕ}
    (u : Ω → Fin n → ℝ) : Prop :=
  ∀ a b, a ≠ b → covariance u a b = 0

/-- The sum of the coordinate second moments. -/
def covarianceTrace {Ω : Type*} [Fintype Ω] {n : ℕ}
    (u : Ω → Fin n → ℝ) : ℝ :=
  ∑ a, covariance u a a

/-- The zero sine-cosine moment preserves diagonal covariance. -/
theorem hasDiagonalCovariance_update {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    [Nonempty Ω] [Nonempty Θ] {n : ℕ}
    (u : Ω → Fin n → ℝ) (s c : Θ → ℝ) (p : Fin n)
    (hu : HasDiagonalCovariance u)
    (hsc : (𝔼 theta : Θ, s theta * c theta) = 0) :
    HasDiagonalCovariance (covarianceUpdate u s c p) := by
  rintro a b hab
  rw [covariance_update, hu a b hab, hsc]
  simp only [mul_zero, zero_mul, sub_zero]
  by_cases hpa : p = a
  · subst a
    simp [stdBasis_apply, hab]
  · simp [stdBasis_apply, hpa]

/-- Trace recurrence for the covariance update when the mixed moment vanishes. -/
theorem covarianceTrace_update {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    [Nonempty Ω] [Nonempty Θ] {n : ℕ}
    (u : Ω → Fin n → ℝ) (s c : Θ → ℝ) (p : Fin n)
    (hsc : (𝔼 theta : Θ, s theta * c theta) = 0) :
    covarianceTrace (covarianceUpdate u s c p) =
      (𝔼 theta : Θ, (s theta) ^ 2) * covarianceTrace u +
        (𝔼 theta : Θ, (c theta) ^ 2) := by
  unfold covarianceTrace
  simp_rw [covariance_update u s c p, hsc]
  simp only [zero_mul, sub_zero]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hbasis : ∑ a, stdBasis p a * stdBasis p a = (1 : ℝ) := by
    change stdBasis p ⬝ᵥ stdBasis p = 1
    simp
  rw [hbasis, mul_one]

/-- The moments used for a uniform angle preserve total covariance trace one. -/
theorem covarianceTrace_update_eq_one {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
    [Nonempty Ω] [Nonempty Θ] {n : ℕ}
    (u : Ω → Fin n → ℝ) (s c : Θ → ℝ) (p : Fin n)
    (hu : covarianceTrace u = 1)
    (hs2 : (𝔼 theta : Θ, (s theta) ^ 2) = 1 / 2)
    (hc2 : (𝔼 theta : Θ, (c theta) ^ 2) = 1 / 2)
    (hsc : (𝔼 theta : Θ, s theta * c theta) = 0) :
    covarianceTrace (covarianceUpdate u s c p) = 1 := by
  rw [covarianceTrace_update u s c p hsc, hu, hs2, hc2]
  norm_num

/-- A constant standard-basis vector starts the covariance induction. -/
theorem hasDiagonalCovariance_stdBasis {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} (p : Fin n) :
    HasDiagonalCovariance (fun _ : Ω ↦ stdBasis p) := by
  intro a b hab
  rw [covariance, Fintype.expect_const]
  by_cases hpa : p = a
  · subst a
    simp [stdBasis_apply, hab]
  · simp [stdBasis_apply, hpa]

/-- A constant standard-basis vector has covariance trace one. -/
theorem covarianceTrace_stdBasis {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {n : ℕ} (p : Fin n) :
    covarianceTrace (fun _ : Ω ↦ stdBasis p) = 1 := by
  unfold covarianceTrace
  simp_rw [covariance, Fintype.expect_const]
  change stdBasis p ⬝ᵥ stdBasis p = 1
  simp

/-! ### The full prefix-vector induction -/

universe u

/-- A right-associated finite history of independent angle samples.  Appending
one sample is definitionally a product, so `Finset.expect_product` supplies the
independence used in the covariance recurrence. -/
def AngleHistory (Theta : Type u) : ℕ → Type u
  | 0 => PUnit
  | Nat.succ k => AngleHistory Theta k × Theta

instance angleHistoryFintype {Theta : Type u} [Fintype Theta] :
    ∀ k, Fintype (AngleHistory Theta k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | Nat.succ k => @instFintypeProd (AngleHistory Theta k) Theta
      (angleHistoryFintype k) inferInstance

instance angleHistoryNonempty {Theta : Type u} [Nonempty Theta] :
    ∀ k, Nonempty (AngleHistory Theta k)
  | 0 => inferInstanceAs (Nonempty PUnit)
  | Nat.succ k => @instNonemptyProd (AngleHistory Theta k) Theta
      (angleHistoryNonempty k) inferInstance

/-- The prefix-vector recursion from Lemma 3.2, for an arbitrary sequence of
coordinate pivots.  Step `k` appends an independent angle and applies
`u_{k+1} = -s(theta_k) u_k + c(theta_k) e_{pivot k}`. -/
def recursivePrefixVector {Theta : Type*} {n : ℕ} (base : Fin n)
    (pivot : ℕ → Fin n) (s c : Theta → ℝ) :
    (k : ℕ) → AngleHistory Theta k → Fin n → ℝ
  | 0, _ => stdBasis base
  | Nat.succ k, z =>
      covarianceUpdate (recursivePrefixVector base pivot s c k) s c (pivot k) z

@[simp]
theorem recursivePrefixVector_zero {Theta : Type*} {n : ℕ} (base : Fin n)
    (pivot : ℕ → Fin n) (s c : Theta → ℝ) (z : AngleHistory Theta 0) :
    recursivePrefixVector base pivot s c 0 z = stdBasis base := rfl

@[simp]
theorem recursivePrefixVector_succ {Theta : Type*} {n : ℕ} (base : Fin n)
    (pivot : ℕ → Fin n) (s c : Theta → ℝ) (k : ℕ)
    (z : AngleHistory Theta (k + 1)) :
    recursivePrefixVector base pivot s c (k + 1) z =
      covarianceUpdate (recursivePrefixVector base pivot s c k) s c (pivot k) z := rfl

/-- A coordinate absent from the base vector and from every pivot used so far
vanishes identically in the prefix vector. -/
theorem recursivePrefixVector_apply_eq_zero {Theta : Type*} {n : ℕ}
    (base q : Fin n) (pivot : ℕ → Fin n) (s c : Theta → ℝ)
    (k : ℕ) (hqbase : base ≠ q)
    (hqpivot : ∀ j, j < k → pivot j ≠ q) :
    ∀ z : AngleHistory Theta k, recursivePrefixVector base pivot s c k z q = 0 := by
  induction k with
  | zero =>
      intro z
      simp [recursivePrefixVector, stdBasis_apply, hqbase]
  | succ k ih =>
      intro z
      rw [recursivePrefixVector_succ]
      change -s z.2 * recursivePrefixVector base pivot s c k z.1 q +
        c z.2 * stdBasis (pivot k) q = 0
      rw [ih (fun j hj ↦ hqpivot j (Nat.lt_succ_of_lt hj)) z.1]
      simp [stdBasis_apply, hqpivot k (Nat.lt_add_one k)]

/-- In particular, a fresh next pivot is orthogonal to the preceding prefix. -/
theorem recursivePrefixVector_freshPivot_eq_zero {Theta : Type*} {n : ℕ}
    (base : Fin n) (pivot : ℕ → Fin n) (s c : Theta → ℝ) (k : ℕ)
    (hbase : base ≠ pivot k) (hfresh : ∀ j, j < k → pivot j ≠ pivot k) :
    ∀ z : AngleHistory Theta k,
      recursivePrefixVector base pivot s c k z (pivot k) = 0 :=
  recursivePrefixVector_apply_eq_zero base (pivot k) pivot s c k hbase hfresh

/-- Every finite prefix has diagonal covariance when each new angle has zero
sine-cosine moment. -/
theorem hasDiagonalCovariance_recursivePrefixVector {Theta : Type*}
    [Fintype Theta] [Nonempty Theta] {n : ℕ} (base : Fin n)
    (pivot : ℕ → Fin n) (s c : Theta → ℝ)
    (hsc : (𝔼 theta : Theta, s theta * c theta) = 0) :
    ∀ k, HasDiagonalCovariance (recursivePrefixVector base pivot s c k) := by
  intro k
  induction k with
  | zero => exact hasDiagonalCovariance_stdBasis base
  | succ k ih =>
      exact hasDiagonalCovariance_update
        (recursivePrefixVector base pivot s c k) s c (pivot k) ih hsc

/-- Every finite prefix has total coordinate second moment one under the
uniform-angle moment identities. -/
theorem covarianceTrace_recursivePrefixVector {Theta : Type*}
    [Fintype Theta] [Nonempty Theta] {n : ℕ} (base : Fin n)
    (pivot : ℕ → Fin n) (s c : Theta → ℝ)
    (hs2 : (𝔼 theta : Theta, (s theta) ^ 2) = 1 / 2)
    (hc2 : (𝔼 theta : Theta, (c theta) ^ 2) = 1 / 2)
    (hsc : (𝔼 theta : Theta, s theta * c theta) = 0) :
    ∀ k, covarianceTrace (recursivePrefixVector base pivot s c k) = 1 := by
  intro k
  induction k with
  | zero => exact covarianceTrace_stdBasis base
  | succ k ih =>
      exact covarianceTrace_update_eq_one
        (recursivePrefixVector base pivot s c k) s c (pivot k) ih hs2 hc2 hsc

/-! ## Uniform permutation averaging -/

/-- The total squared energy over ordered pairs of distinct coordinates is twice
the half Hilbert--Schmidt norm squared. -/
theorem sum_orderedPair_sq_eq_two_hsNormSq {n : ℕ} (A : Mat n) (hA : Aᵀ = -A) :
    (∑ q : Fin 2 ↪ Fin n, (A (q 0) (q 1)) ^ 2) = 2 * hsNormSq A := by
  classical
  let pairEnergy : Fin n × Fin n → ℝ := fun q ↦ (A q.1 q.2) ^ 2
  have hdiag (i : Fin n) : A i i = 0 := by
    have h := congrFun₂ hA i i
    change A i i = -A i i at h
    linarith
  have hoff :
      (∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, pairEnergy q) =
        ∑ q : Fin n × Fin n, pairEnergy q := by
    have hpartition := Fintype.sum_subtype_add_sum_subtype
      (fun q : Fin n × Fin n ↦ q.1 ≠ q.2) pairEnergy
    have hz : ∑ q : {q : Fin n × Fin n // ¬q.1 ≠ q.2}, pairEnergy q = 0 := by
      apply Finset.sum_eq_zero
      intro q _
      have heq : q.1.1 = q.1.2 := not_ne_iff.mp q.2
      simp [pairEnergy, heq, hdiag]
    rw [hz, add_zero] at hpartition
    exact hpartition
  calc
    (∑ q : Fin 2 ↪ Fin n, (A (q 0) (q 1)) ^ 2) =
        ∑ q : {q : Fin n × Fin n // q.1 ≠ q.2}, pairEnergy q := by
          apply Fintype.sum_equiv Function.Embedding.twoEmbeddingEquiv
          intro q
          rfl
    _ = ∑ q : Fin n × Fin n, pairEnergy q := hoff
    _ = ∑ i, ∑ j, (A i j) ^ 2 := by
      rw [Fintype.sum_prod_type]
    _ = 2 * hsNormSq A := by
      rw [hsNormSq_eq_sum]
      ring

/-- Mean squared entry over a uniform ordered pair of distinct coordinates. -/
theorem expect_orderedPair_sq {n : ℕ} (hn : 2 ≤ n) (A : Mat n) (hA : Aᵀ = -A) :
    (𝔼 q : Fin 2 ↪ Fin n, (A (q 0) (q 1)) ^ 2) =
      (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  have hcard : Fintype.card (Fin 2 ↪ Fin n) = n * (n - 1) := by
    rw [Fintype.card_embedding_eq]
    simp only [Fintype.card_fin, Nat.descFactorial_succ, tsub_zero,
      Nat.descFactorial_zero, mul_one]
    exact Nat.mul_comm _ _
  have havg := Fintype.card_mul_expect
    (fun q : Fin 2 ↪ Fin n ↦ (A (q 0) (q 1)) ^ 2)
  rw [hcard, sum_orderedPair_sq_eq_two_hsNormSq A hA] at havg
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hden : (n : ℝ) * (n - 1) ≠ 0 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega))
  rw [Nat.cast_mul, hcast] at havg
  apply (eq_div_iff hden).2
  simpa [Nat.cast_mul, mul_comm] using havg

/-- The manuscript's permutation-coordinate average, before summing frame directions. -/
theorem expect_permuteConjugate_entry_sq {n : ℕ} (hn : 2 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) {a b : Fin n} (hab : a ≠ b) :
    (𝔼 sigma : Equiv.Perm (Fin n), (permuteConjugate sigma A a b) ^ 2) =
      (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  let _ : MulAction.IsPretransitive (Equiv.Perm (Fin n)) (Fin 2 ↪ Fin n) :=
    Equiv.Perm.isMultiplyPretransitive (Fin n) 2
  have horbit := expect_group_orbit_eq
    (G := Equiv.Perm (Fin n))
    (f := fun q : Fin 2 ↪ Fin n ↦ (A (q 0) (q 1)) ^ 2)
    (Function.Embedding.embFinTwo hab)
  rw [expect_orderedPair_sq hn A hA] at horbit
  simpa [Function.Embedding.smul_apply, Equiv.Perm.smul_def,
    Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one] using horbit

/-- Uniform even permutations already give the same coordinate average when `n ≥ 4`.
This is the two-transitivity range of the alternating group. -/
theorem expect_evenPermuteConjugate_entry_sq {n : ℕ} (hn : 4 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) {a b : Fin n} (hab : a ≠ b) :
    (𝔼 sigma : alternatingGroup (Fin n),
      (permuteConjugate (sigma : Equiv.Perm (Fin n)) A a b) ^ 2) =
        (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  let _ : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) (n - 2) := by
    simpa using alternatingGroup.isMultiplyPretransitive (Fin n)
  have htwo : MulAction.IsPretransitive (alternatingGroup (Fin n)) (Fin 2 ↪ Fin n) :=
    MulAction.isMultiplyPretransitive_of_le
      (G := alternatingGroup (Fin n)) (α := Fin n) (m := 2) (n := n - 2)
      (by omega) (by simp)
  have horbit := @expect_group_orbit_eq
    (alternatingGroup (Fin n)) (Fin 2 ↪ Fin n)
    inferInstance inferInstance inferInstance inferInstance htwo
    (fun q : Fin 2 ↪ Fin n ↦ (A (q 0) (q 1)) ^ 2)
    (Function.Embedding.embFinTwo hab)
  rw [expect_orderedPair_sq (by omega) A hA] at horbit
  simpa [Function.Embedding.smul_apply, Subgroup.smul_def,
    Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one] using horbit

/-- Multiplying uniform even permutations by one transposition gives the odd-parity
coordinate average. -/
theorem expect_oddPermuteConjugate_entry_sq {n : ℕ} (hn : 4 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) {a b r s : Fin n} (hab : a ≠ b) (_hrs : r ≠ s) :
    (𝔼 sigma : alternatingGroup (Fin n),
      (permuteConjugate
        ((sigma : Equiv.Perm (Fin n)) * Equiv.swap r s) A a b) ^ 2) =
        (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  let _ : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) (n - 2) := by
    simpa using alternatingGroup.isMultiplyPretransitive (Fin n)
  have htwo : MulAction.IsPretransitive (alternatingGroup (Fin n)) (Fin 2 ↪ Fin n) :=
    MulAction.isMultiplyPretransitive_of_le
      (G := alternatingGroup (Fin n)) (α := Fin n) (m := 2) (n := n - 2)
      (by omega) (by simp)
  have hswap : Equiv.swap r s a ≠ Equiv.swap r s b :=
    (Equiv.swap r s).injective.ne hab
  have horbit := @expect_group_orbit_eq
    (alternatingGroup (Fin n)) (Fin 2 ↪ Fin n)
    inferInstance inferInstance inferInstance inferInstance htwo
    (fun q : Fin 2 ↪ Fin n ↦ (A (q 0) (q 1)) ^ 2)
    (Function.Embedding.embFinTwo hswap)
  rw [expect_orderedPair_sq (by omega) A hA] at horbit
  simpa [Function.Embedding.smul_apply, Subgroup.smul_def, Equiv.Perm.mul_apply,
    Function.Embedding.embFinTwo_apply_zero, Function.Embedding.embFinTwo_apply_one] using horbit

/-- A bijective parameterization of either parity class by the alternating group. -/
def parityPermutation {n : ℕ} (odd : Bool) (r s : Fin n)
    (sigma : alternatingGroup (Fin n)) : Equiv.Perm (Fin n) :=
  if odd then (sigma : Equiv.Perm (Fin n)) * Equiv.swap r s else sigma

theorem parityPermutation_sign {n : ℕ} (odd : Bool) {r s : Fin n} (hrs : r ≠ s)
    (sigma : alternatingGroup (Fin n)) :
    Equiv.Perm.sign (parityPermutation odd r s sigma) = if odd then -1 else 1 := by
  have hsigma : Equiv.Perm.sign (sigma : Equiv.Perm (Fin n)) = 1 :=
    Equiv.Perm.mem_alternatingGroup.mp sigma.property
  cases odd <;> simp [parityPermutation, hsigma, Equiv.Perm.sign_swap hrs]

theorem parityPermutation_injective {n : ℕ} (odd : Bool) {r s : Fin n} :
    Function.Injective (parityPermutation odd r s) := by
  intro sigma pi h
  apply Subtype.ext
  cases odd
  · simpa [parityPermutation] using h
  · have h' :
        (sigma : Equiv.Perm (Fin n)) * Equiv.swap r s =
          (pi : Equiv.Perm (Fin n)) * Equiv.swap r s := by
        simpa [parityPermutation] using h
    exact mul_right_cancel h'

theorem parityPermutation_surjective_on {n : ℕ} (odd : Bool) {r s : Fin n} (hrs : r ≠ s)
    (pi : Equiv.Perm (Fin n))
    (hpi : Equiv.Perm.sign pi = if odd then -1 else 1) :
    ∃ sigma : alternatingGroup (Fin n), parityPermutation odd r s sigma = pi := by
  cases odd with
  | false =>
      have hpi' : Equiv.Perm.sign pi = 1 := by simpa using hpi
      exact ⟨⟨pi, Equiv.Perm.mem_alternatingGroup.mpr hpi'⟩, by simp [parityPermutation]⟩
  | true =>
      have hpi' : Equiv.Perm.sign pi = -1 := by simpa using hpi
      have heven : pi * Equiv.swap r s ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        simp [hpi', Equiv.Perm.sign_swap hrs]
      refine ⟨⟨pi * Equiv.swap r s, heven⟩, ?_⟩
      simp [parityPermutation, mul_assoc]

/-- Splitting a permutation into its parity bit and its even part.  Right
multiplication by the fixed transposition represents the odd coset. -/
def parityDecomposition {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    (alternatingGroup (Fin n) × Bool) ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun z ↦ parityPermutation z.2 r s z.1) ⟨by
    rintro ⟨sigma, odd⟩ ⟨tau, odd'⟩ h
    have hsign := congrArg Equiv.Perm.sign h
    rw [parityPermutation_sign odd hrs sigma,
      parityPermutation_sign odd' hrs tau] at hsign
    have hodd : odd = odd' := by
      cases odd <;> cases odd' <;> simp_all
    subst odd'
    have hsigma : sigma = tau := parityPermutation_injective odd h
    exact Prod.ext hsigma rfl
  , by
    intro pi
    rcases Int.units_eq_one_or (Equiv.Perm.sign pi) with hpi | hpi
    · let sigma : alternatingGroup (Fin n) :=
        ⟨pi, Equiv.Perm.mem_alternatingGroup.mpr hpi⟩
      exact ⟨(sigma, false), by simp [parityPermutation, sigma]⟩
    · have heven : pi * Equiv.swap r s ∈ alternatingGroup (Fin n) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        simp [hpi, Equiv.Perm.sign_swap hrs]
      let sigma : alternatingGroup (Fin n) := ⟨pi * Equiv.swap r s, heven⟩
      exact ⟨(sigma, true), by simp [parityPermutation, sigma, mul_assoc]⟩
  ⟩

/-- Even permutations give the full permutation-coordinate average already for
`n ≥ 2`.  The odd coset is paired with the even coset by swapping the two
observed coordinates; skew-symmetry makes the squared entry unchanged. -/
theorem expect_evenPermuteConjugate_entry_sq_of_two {n : ℕ} (hn : 2 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) {a b : Fin n} (hab : a ≠ b) :
    (𝔼 sigma : alternatingGroup (Fin n),
      (permuteConjugate (sigma : Equiv.Perm (Fin n)) A a b) ^ 2) =
        (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  let decomp := parityDecomposition hab
  let f : Equiv.Perm (Fin n) → ℝ :=
    fun sigma ↦ (permuteConjugate sigma A a b) ^ 2
  have hswap (sigma : alternatingGroup (Fin n)) :
      f (parityPermutation true a b sigma) = f (sigma : Equiv.Perm (Fin n)) := by
    simp only [f, parityPermutation, ite_true, permuteConjugate_apply,
      Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hskew := congrFun₂ hA
      ((sigma : Equiv.Perm (Fin n)) b) ((sigma : Equiv.Perm (Fin n)) a)
    change A ((sigma : Equiv.Perm (Fin n)) a) ((sigma : Equiv.Perm (Fin n)) b) =
      -A ((sigma : Equiv.Perm (Fin n)) b) ((sigma : Equiv.Perm (Fin n)) a) at hskew
    rw [← neg_eq_iff_eq_neg] at hskew
    rw [← hskew]
    ring
  have hdecomp :
      (𝔼 sigma : Equiv.Perm (Fin n), f sigma) =
        𝔼 z : alternatingGroup (Fin n) × Bool, f (decomp z) := by
    apply Fintype.expect_equiv decomp.symm
    intro sigma
    exact congrArg f (decomp.apply_symm_apply sigma).symm
  have hproduct :
      (𝔼 z : alternatingGroup (Fin n) × Bool, f (decomp z)) =
        𝔼 sigma : alternatingGroup (Fin n), f (sigma : Equiv.Perm (Fin n)) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    apply Finset.expect_congr rfl
    intro sigma _
    change (𝔼 odd : Bool, f (parityPermutation odd a b sigma)) =
      f (sigma : Equiv.Perm (Fin n))
    calc
      (𝔼 odd : Bool, f (parityPermutation odd a b sigma)) =
          𝔼 _odd : Bool, f (sigma : Equiv.Perm (Fin n)) := by
            apply Finset.expect_congr rfl
            intro odd _
            cases odd
            · simp [parityPermutation]
            · exact hswap sigma
      _ = f (sigma : Equiv.Perm (Fin n)) := Fintype.expect_const _
  calc
    (𝔼 sigma : alternatingGroup (Fin n),
      (permuteConjugate (sigma : Equiv.Perm (Fin n)) A a b) ^ 2) =
        𝔼 sigma : alternatingGroup (Fin n), f (sigma : Equiv.Perm (Fin n)) := rfl
    _ = 𝔼 sigma : Equiv.Perm (Fin n), f sigma := (hdecomp.trans hproduct).symm
    _ = (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) :=
      expect_permuteConjugate_entry_sq hn A hA hab

/-- Odd permutations give the same coordinate average for `n ≥ 2`. -/
theorem expect_oddPermuteConjugate_entry_sq_of_two {n : ℕ} (hn : 2 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) {a b r s : Fin n} (hab : a ≠ b) (_hrs : r ≠ s) :
    (𝔼 sigma : alternatingGroup (Fin n),
      (permuteConjugate
        ((sigma : Equiv.Perm (Fin n)) * Equiv.swap r s) A a b) ^ 2) =
        (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  have hswap : Equiv.swap r s a ≠ Equiv.swap r s b :=
    (Equiv.swap r s).injective.ne hab
  simpa [Equiv.Perm.mul_apply] using
    expect_evenPermuteConjugate_entry_sq_of_two hn A hA hswap

/-- Exact coordinate average for a prescribed parity, parameterized without conditioning
by a uniform element of the alternating group. -/
theorem expect_fixedParity_entry_sq {n : ℕ} (hn : 2 ≤ n) (odd : Bool)
    (A : Mat n) (hA : Aᵀ = -A) {a b r s : Fin n} (hab : a ≠ b) (hrs : r ≠ s) :
    (𝔼 sigma : alternatingGroup (Fin n),
      (permuteConjugate (parityPermutation odd r s sigma) A a b) ^ 2) =
        (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  cases odd
  · simpa [parityPermutation] using expect_evenPermuteConjugate_entry_sq_of_two hn A hA hab
  · simpa [parityPermutation] using expect_oddPermuteConjugate_entry_sq_of_two hn A hA hab hrs

/-! ## The isotropic projection identity -/

/-- Expand a simple bivector against a coordinate vector in the `E` generators. -/
theorem wedge_stdBasis_eq_sum_E {n : ℕ} (u : Fin n → ℝ) (p : Fin n) :
    wedge u (stdBasis p) = ∑ a, u a • E a p := by
  ext i j
  rw [wedge]
  change u i * stdBasis p j - stdBasis p i * u j = (∑ a, u a • E a p) i j
  have hrhs :
      (∑ a, u a • E a p) i j = ∑ a, u a * E a p i j := by
    have hrow :
        (∑ a, u a • E a p) i = ∑ a, (u a • E a p) i :=
      Finset.sum_apply i Finset.univ (fun a ↦ u a • E a p)
    calc
      (∑ a, u a • E a p) i j = (∑ a, (u a • E a p) i) j := congrFun hrow j
      _ = ∑ a, (u a • E a p) i j :=
        Finset.sum_apply j Finset.univ (fun a ↦ (u a • E a p) i)
      _ = ∑ a, u a * E a p i j := by simp
  rw [hrhs]
  by_cases hij : i = j <;> by_cases hpi : p = i <;> by_cases hpj : p = j <;>
    simp_all [stdBasis, E_apply]

/-- Pairing a skew matrix with `u ∧ e_p` is the corresponding coordinate linear form. -/
theorem hsInner_skew_wedge_stdBasis {n : ℕ} (A : Mat n) (hA : Aᵀ = -A)
    (u : Fin n → ℝ) (p : Fin n) :
    hsInner A (wedge u (stdBasis p)) = ∑ a, u a * A a p := by
  rw [wedge_stdBasis_eq_sum_E, hsInner_sum_right]
  simp_rw [hsInner_smul_right, hsInner_skew_E A hA]

/-- A diagonal covariance turns the second moment of a linear form into a weighted
sum of squared coordinates. -/
theorem expect_sq_linearForm_of_diagonalCovariance {Ω : Type*} [Fintype Ω]
    {n : ℕ} (u : Ω → Fin n → ℝ) (hu : HasDiagonalCovariance u)
    (x : Fin n → ℝ) :
    (𝔼 omega : Ω, (∑ a, u omega a * x a) ^ 2) =
      ∑ a, covariance u a a * (x a) ^ 2 := by
  have hmul (omega : Ω) (a b : Fin n) :
      (u omega a * x a) * (u omega b * x b) =
        (u omega a * u omega b) * (x a * x b) := by ring
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [Finset.expect_sum_comm]
  simp_rw [Finset.expect_sum_comm]
  simp_rw [hmul]
  simp_rw [← Finset.expect_mul]
  simp only [covariance]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · intro b _ hba
    have hub := hu a b (Ne.symm hba)
    unfold covariance at hub
    rw [hub]
    simp
  · simp

/-- Angle averaging of one frame projection, in the exact form used by isotropy. -/
theorem expect_hsInner_wedge_sq {Ω : Type*} [Fintype Ω] {n : ℕ}
    (A : Mat n) (hA : Aᵀ = -A) (u : Ω → Fin n → ℝ)
    (hu : HasDiagonalCovariance u) (p : Fin n) :
    (𝔼 omega : Ω, (hsInner A (wedge (u omega) (stdBasis p))) ^ 2) =
      ∑ a, covariance u a a * (A a p) ^ 2 := by
  simp_rw [hsInner_skew_wedge_stdBasis A hA]
  exact expect_sq_linearForm_of_diagonalCovariance u hu (fun a ↦ A a p)

theorem skew_diagonal_eq_zero {n : ℕ} (A : Mat n) (hA : Aᵀ = -A) (i : Fin n) :
    A i i = 0 := by
  have h := congrFun₂ hA i i
  change A i i = -A i i at h
  linarith

/-- After permutation averaging, any weights of total mass one away from a fixed
pivot give the same mean squared entry. -/
theorem expect_weighted_permuteConjugate_pivot {n : ℕ} (hn : 2 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) (p : Fin n) (w : Fin n → ℝ)
    (hwSum : ∑ a, w a = 1) (hwPivot : w p = 0) :
    (𝔼 sigma : Equiv.Perm (Fin n),
      ∑ a, w a * (permuteConjugate sigma A a p) ^ 2) =
        (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  rw [Finset.expect_sum_comm]
  have hterm (a : Fin n) :
      (𝔼 sigma : Equiv.Perm (Fin n),
        w a * (permuteConjugate sigma A a p) ^ 2) =
          w a * ((2 * hsNormSq A) / ((n : ℝ) * (n - 1))) := by
    rw [← Finset.mul_expect]
    by_cases hap : a = p
    · subst a
      simp [hwPivot]
    · rw [expect_permuteConjugate_entry_sq hn A hA hap]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hwSum, one_mul]

/-- Exact `2/n` identity after summing `n-1` weighted projection directions. -/
theorem expect_weighted_projection_isotropy {n : ℕ} (hn : 2 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) (pivot : Fin (n - 1) → Fin n)
    (w : Fin (n - 1) → Fin n → ℝ)
    (hwSum : ∀ k, ∑ a, w k a = 1)
    (hwPivot : ∀ k, w k (pivot k) = 0) :
    (𝔼 sigma : Equiv.Perm (Fin n),
      ∑ k, ∑ a, w k a * (permuteConjugate sigma A a (pivot k)) ^ 2) =
        (2 / (n : ℝ)) * hsNormSq A := by
  rw [Finset.expect_sum_comm]
  simp_rw [expect_weighted_permuteConjugate_pivot hn A hA _ _ (hwSum _) (hwPivot _)]
  rw [Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega))
  rw [hcast]
  field_simp

/-- Weighted one-pivot average with either prescribed permutation parity. -/
theorem expect_weighted_fixedParity_pivot {n : ℕ} (hn : 2 ≤ n) (odd : Bool)
    (A : Mat n) (hA : Aᵀ = -A) {r s : Fin n} (hrs : r ≠ s)
    (p : Fin n) (w : Fin n → ℝ)
    (hwSum : ∑ a, w a = 1) (hwPivot : w p = 0) :
    (𝔼 sigma : alternatingGroup (Fin n),
      ∑ a, w a *
        (permuteConjugate (parityPermutation odd r s sigma) A a p) ^ 2) =
          (2 * hsNormSq A) / ((n : ℝ) * (n - 1)) := by
  rw [Finset.expect_sum_comm]
  have hterm (a : Fin n) :
      (𝔼 sigma : alternatingGroup (Fin n),
        w a * (permuteConjugate (parityPermutation odd r s sigma) A a p) ^ 2) =
          w a * ((2 * hsNormSq A) / ((n : ℝ) * (n - 1))) := by
    rw [← Finset.mul_expect]
    by_cases hap : a = p
    · subst a
      simp [hwPivot]
    · rw [expect_fixedParity_entry_sq hn odd A hA hap hrs]
  simp_rw [hterm]
  rw [← Finset.sum_mul, hwSum, one_mul]

/-- Fixed-parity version of the exact `2/n` weighted projection identity. -/
theorem expect_weighted_fixedParity_projection_isotropy {n : ℕ} (hn : 2 ≤ n)
    (odd : Bool) (A : Mat n) (hA : Aᵀ = -A) {r s : Fin n} (hrs : r ≠ s)
    (pivot : Fin (n - 1) → Fin n) (w : Fin (n - 1) → Fin n → ℝ)
    (hwSum : ∀ k, ∑ a, w k a = 1)
    (hwPivot : ∀ k, w k (pivot k) = 0) :
    (𝔼 sigma : alternatingGroup (Fin n),
      ∑ k, ∑ a, w k a *
        (permuteConjugate (parityPermutation odd r s sigma) A a (pivot k)) ^ 2) =
          (2 / (n : ℝ)) * hsNormSq A := by
  rw [Finset.expect_sum_comm]
  simp_rw [expect_weighted_fixedParity_pivot hn odd A hA hrs _ _ (hwSum _) (hwPivot _)]
  rw [Finset.sum_const]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by positivity
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ n by omega))
  rw [hcast]
  field_simp

/-- Finite-angle form of Lemma 3.3.  Only the diagonal covariance and unit
covariance trace furnished by Lemma 3.2 are used. -/
theorem expect_frame_projection_isotropy {Ω : Type*} [Fintype Ω] {n : ℕ} (hn : 2 ≤ n)
    (A : Mat n) (hA : Aᵀ = -A) (pivot : Fin (n - 1) → Fin n)
    (u : Ω → Fin (n - 1) → Fin n → ℝ)
    (huDiag : ∀ k, HasDiagonalCovariance (fun omega ↦ u omega k))
    (huTrace : ∀ k, covarianceTrace (fun omega ↦ u omega k) = 1)
    (huPivot : ∀ omega k, u omega k (pivot k) = 0) :
    (𝔼 sigma : Equiv.Perm (Fin n), 𝔼 omega : Ω,
      ∑ k, (hsInner (permuteConjugate sigma A)
        (wedge (u omega k) (stdBasis (pivot k)))) ^ 2) =
          (2 / (n : ℝ)) * hsNormSq A := by
  let w : Fin (n - 1) → Fin n → ℝ :=
    fun k a ↦ covariance (fun omega ↦ u omega k) a a
  have hwSum (k : Fin (n - 1)) : ∑ a, w k a = 1 := by
    exact huTrace k
  have hwPivot (k : Fin (n - 1)) : w k (pivot k) = 0 := by
    unfold w covariance
    apply Finset.expect_eq_zero
    intro omega _
    simp [huPivot omega k]
  calc
    (𝔼 sigma : Equiv.Perm (Fin n), 𝔼 omega : Ω,
      ∑ k, (hsInner (permuteConjugate sigma A)
        (wedge (u omega k) (stdBasis (pivot k)))) ^ 2) =
        𝔼 sigma : Equiv.Perm (Fin n),
          ∑ k, ∑ a, w k a * (permuteConjugate sigma A a (pivot k)) ^ 2 := by
            apply Finset.expect_congr rfl
            intro sigma _
            rw [Finset.expect_sum_comm]
            apply Finset.sum_congr rfl
            intro k _
            rw [expect_hsInner_wedge_sq
              (permuteConjugate sigma A) (permuteConjugate_transpose sigma A hA)
              (fun omega ↦ u omega k) (huDiag k) (pivot k)]
    _ = (2 / (n : ℝ)) * hsNormSq A :=
      expect_weighted_projection_isotropy hn A hA pivot w hwSum hwPivot

/-- Fixed-permutation-parity finite-angle form of Lemma 3.3 for `n ≥ 2`. -/
theorem expect_fixedParity_frame_projection_isotropy {Ω : Type*} [Fintype Ω]
    {n : ℕ} (hn : 2 ≤ n) (odd : Bool) (A : Mat n) (hA : Aᵀ = -A)
    {r s : Fin n} (hrs : r ≠ s) (pivot : Fin (n - 1) → Fin n)
    (u : Ω → Fin (n - 1) → Fin n → ℝ)
    (huDiag : ∀ k, HasDiagonalCovariance (fun omega ↦ u omega k))
    (huTrace : ∀ k, covarianceTrace (fun omega ↦ u omega k) = 1)
    (huPivot : ∀ omega k, u omega k (pivot k) = 0) :
    (𝔼 sigma : alternatingGroup (Fin n), 𝔼 omega : Ω,
      ∑ k, (hsInner (permuteConjugate (parityPermutation odd r s sigma) A)
        (wedge (u omega k) (stdBasis (pivot k)))) ^ 2) =
          (2 / (n : ℝ)) * hsNormSq A := by
  let w : Fin (n - 1) → Fin n → ℝ :=
    fun k a ↦ covariance (fun omega ↦ u omega k) a a
  have hwSum (k : Fin (n - 1)) : ∑ a, w k a = 1 := by
    exact huTrace k
  have hwPivot (k : Fin (n - 1)) : w k (pivot k) = 0 := by
    unfold w covariance
    apply Finset.expect_eq_zero
    intro omega _
    simp [huPivot omega k]
  calc
    (𝔼 sigma : alternatingGroup (Fin n), 𝔼 omega : Ω,
      ∑ k, (hsInner (permuteConjugate (parityPermutation odd r s sigma) A)
        (wedge (u omega k) (stdBasis (pivot k)))) ^ 2) =
        𝔼 sigma : alternatingGroup (Fin n),
          ∑ k, ∑ a, w k a *
            (permuteConjugate (parityPermutation odd r s sigma) A a (pivot k)) ^ 2 := by
              apply Finset.expect_congr rfl
              intro sigma _
              rw [Finset.expect_sum_comm]
              apply Finset.sum_congr rfl
              intro k _
              rw [expect_hsInner_wedge_sq
                (permuteConjugate (parityPermutation odd r s sigma) A)
                (permuteConjugate_transpose (parityPermutation odd r s sigma) A hA)
                (fun omega ↦ u omega k) (huDiag k) (pivot k)]
    _ = (2 / (n : ℝ)) * hsNormSq A :=
      expect_weighted_fixedParity_projection_isotropy
        hn odd A hA hrs pivot w hwSum hwPivot

end


end RotationMixing

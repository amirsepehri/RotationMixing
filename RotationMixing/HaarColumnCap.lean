import RotationMixing.HaarSmallBall
import RotationMixing.SphericalHaar

/-!
# Conditional Haar column cap bounds

This file develops the missing probabilistic input for the Haar small-ball argument.
It first transports the normalized-Gaussian estimate from `SphereCap` to the
canonical Haar/Gaussian probability on a Euclidean unit sphere.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace RotationMixing

section ProductGaussianCoordinates

/-- Insert a distinguished last coordinate into a finite real tuple. -/
noncomputable def gaussianProductToPi (k : ℕ) :
    (Fin k → ℝ) × ℝ → (Fin (k + 1) → ℝ) :=
  fun p ↦ (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm (p.2, p.1)

@[simp]
theorem gaussianProductToPi_last (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    gaussianProductToPi k p (Fin.last k) = p.2 := by
  simp [gaussianProductToPi, MeasurableEquiv.piFinSuccAbove_symm_apply]

@[simp]
theorem gaussianProductToPi_castSucc (k : ℕ) (p : (Fin k → ℝ) × ℝ) (i : Fin k) :
    gaussianProductToPi k p i.castSucc = p.1 i := by
  simp [gaussianProductToPi, MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem gaussianProductToPi_map (k : ℕ) :
    Measure.map (gaussianProductToPi k)
        ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).prod (gaussianReal 0 1)) =
      Measure.pi (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) := by
  let μ : Fin (k + 1) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hsplit := measurePreserving_piFinSuccAbove μ (Fin.last k)
  have hswap : MeasurePreserving Prod.swap
      ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).prod (gaussianReal 0 1))
      ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1))) :=
    Measure.measurePreserving_swap
  exact (hsplit.symm.comp hswap).map_eq

/-- The corresponding Euclidean vector. -/
noncomputable def gaussianProductToEuclidean (k : ℕ) :
    (Fin k → ℝ) × ℝ → EuclideanSpace ℝ (Fin (k + 1)) :=
  fun p ↦ WithLp.toLp 2 (gaussianProductToPi k p)

theorem measurable_gaussianProductToEuclidean (k : ℕ) :
    Measurable (gaussianProductToEuclidean k) := by
  unfold gaussianProductToEuclidean gaussianProductToPi
  fun_prop

theorem gaussianProductToEuclidean_map (k : ℕ) :
    Measure.map (gaussianProductToEuclidean k)
        ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).prod (gaussianReal 0 1)) =
      stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) := by
  change Measure.map (fun p ↦ WithLp.toLp 2 (gaussianProductToPi k p))
    ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).prod (gaussianReal 0 1)) = _
  calc
    _ = Measure.map (WithLp.toLp 2)
        (Measure.map (gaussianProductToPi k)
          ((Measure.pi (fun _ : Fin k ↦ gaussianReal 0 1)).prod
            (gaussianReal 0 1))) := by
      rw [Measure.map_map]
      · rfl
      · fun_prop
      · unfold gaussianProductToPi
        fun_prop
    _ = _ := by rw [gaussianProductToPi_map, map_pi_eq_stdGaussian]

@[simp]
theorem gaussianProductToEuclidean_last (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    (gaussianProductToEuclidean k p).ofLp (Fin.last k) = p.2 := by
  simp [gaussianProductToEuclidean]

@[simp]
theorem gaussianProductToEuclidean_castSucc
    (k : ℕ) (p : (Fin k → ℝ) × ℝ) (i : Fin k) :
    (gaussianProductToEuclidean k p).ofLp i.castSucc = p.1 i := by
  simp [gaussianProductToEuclidean]

theorem norm_gaussianProductToEuclidean (k : ℕ) (p : (Fin k → ℝ) × ℝ) :
    ‖gaussianProductToEuclidean k p‖ =
      Real.sqrt (p.2 ^ 2 + ∑ i, p.1 i ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  simp only [gaussianProductToEuclidean_castSucc, gaussianProductToEuclidean_last,
    Real.norm_eq_abs, sq_abs]
  congr 1
  ring

end ProductGaussianCoordinates

section EuclideanSphereCap

/-- A cap about the last coordinate vector on the Euclidean unit sphere. -/
def unitSphereLastCap (k : ℕ) (a : ℝ) :
    Set (UnitSphere (EuclideanSpace ℝ (Fin (k + 1)))) :=
  {x | a ≤ (x.1.ofLp (Fin.last k))}

theorem measurableSet_unitSphereLastCap (k : ℕ) (a : ℝ) :
    MeasurableSet (unitSphereLastCap k a) := by
  change MeasurableSet
    ((fun x : UnitSphere (EuclideanSpace ℝ (Fin (k + 1))) ↦
      x.1.ofLp (Fin.last k)) ⁻¹' Ici a)
  exact measurableSet_Ici.preimage (by fun_prop)

/-- An origin value for the normalization map that lies outside every positive
last-coordinate cap. -/
noncomputable def negativeLastUnitSpherePoint (k : ℕ) :
    UnitSphere (EuclideanSpace ℝ (Fin (k + 1))) :=
  unitSphereMap (LinearIsometryEquiv.neg ℝ)
    (coordinateUnitSpherePoint (Fin.last k))

@[simp]
theorem negativeLastUnitSpherePoint_last (k : ℕ) :
    (negativeLastUnitSpherePoint k).1.ofLp (Fin.last k) = -1 := by
  simp [negativeLastUnitSpherePoint, coordinateUnitSpherePoint,
    EuclideanSpace.basisFun_apply]

/-- Pulling a last-coordinate cap back through normalized product-Gaussian
coordinates gives exactly the analytic event used in `SphereCap`. -/
theorem preimage_gaussianDirection_negativeLast_unitSphereLastCap
    (k : ℕ) {a : ℝ} (ha0 : 0 < a) :
    (gaussianDirection (negativeLastUnitSpherePoint k) ∘
        gaussianProductToEuclidean k) ⁻¹' unitSphereLastCap k a =
      gaussianDirectionCapEvent k a := by
  ext p
  rcases p with ⟨y, x⟩
  change a ≤ (gaussianDirection (negativeLastUnitSpherePoint k)
      (gaussianProductToEuclidean k (y, x))).1.ofLp (Fin.last k) ↔
    a ≤ x / Real.sqrt (x ^ 2 + ∑ i, y i ^ 2)
  by_cases hp : y = 0 ∧ x = 0
  · rcases hp with ⟨rfl, rfl⟩
    have hzero : gaussianProductToEuclidean k (0, 0) = 0 := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp
      · simp
    rw [hzero, gaussianDirection_zero, negativeLastUnitSpherePoint_last]
    simp only [Pi.zero_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero, add_zero, Real.sqrt_zero, zero_div]
    change (a ≤ (-1 : ℝ) ↔ a ≤ 0)
    constructor <;> intro h <;> linarith
  · have hv : gaussianProductToEuclidean k (y, x) ≠ 0 := by
      intro hv
      have hx : x = 0 := by
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦
          z.ofLp (Fin.last k)) hv
        simpa using h
      have hy : y = 0 := by
        funext i
        have h := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 1)) ↦
          z.ofLp i.castSucc) hv
        simpa using h
      exact hp ⟨hy, hx⟩
    rw [show (gaussianDirection (negativeLastUnitSpherePoint k)
        (gaussianProductToEuclidean k (y, x)) :
          EuclideanSpace ℝ (Fin (k + 1))) =
        ‖gaussianProductToEuclidean k (y, x)‖⁻¹ •
          gaussianProductToEuclidean k (y, x) from
      gaussianDirection_apply_ne_zero _ hv]
    rw [norm_gaussianProductToEuclidean]
    simp [div_eq_inv_mul]

/-- The canonical Gaussian/Haar probability on a `(k+1)`-dimensional sphere
obeys the scalar Gaussian cap estimate in the distinguished last direction. -/
theorem gaussianSphereProbability_unitSphereLastCap_le
    (k : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (gaussianSphereProbability (k + 1) (Nat.succ_pos k) :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin (k + 1)))))
        (unitSphereLastCap k a) ≤
      ENNReal.ofReal ((1 / 2) * (1 - a ^ 2) ^ ((k : ℝ) / 2)) := by
  rw [← gaussianDirectionProbability_eq_gaussianSphereProbability
    (Nat.succ_pos k) (negativeLastUnitSpherePoint k)]
  simp only [gaussianDirectionProbability_toMeasure]
  rw [← gaussianProductToEuclidean_map k]
  rw [Measure.map_map (measurable_gaussianDirection _)
    (measurable_gaussianProductToEuclidean k)]
  rw [Measure.map_apply
    ((measurable_gaussianDirection _).comp
      (measurable_gaussianProductToEuclidean k))
    (measurableSet_unitSphereLastCap k a)]
  rw [preimage_gaussianDirection_negativeLast_unitSphereLastCap k ha0]
  exact gaussianDirectionCapEvent_measure_le k ha0 ha1

/-- A half-space cap on the unit sphere, written using the ambient inner product. -/
def unitSphereInnerCap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w : E) (a : ℝ) : Set (UnitSphere E) :=
  {x | a ≤ inner ℝ w x.1}

theorem measurableSet_unitSphereInnerCap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (w : E) (a : ℝ) :
    MeasurableSet (unitSphereInnerCap w a) := by
  change MeasurableSet ((fun x : UnitSphere E ↦ inner ℝ w x.1) ⁻¹' Ici a)
  exact measurableSet_Ici.preimage (by fun_prop)

/-- The same cap estimate in an arbitrary real finite-dimensional inner-product
space of dimension `k+1`, for a unit normal vector. -/
theorem gaussianDirectionProbability_unitSphereInnerCap_le_of_norm_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (hrank : Module.finrank ℝ E = k + 1)
    (u : UnitSphere E) (w : E) (hw : ‖w‖ = 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (gaussianDirectionProbability u : Measure (UnitSphere E))
        (unitSphereInnerCap w a) ≤
      ENNReal.ofReal ((1 / 2) * (1 - a ^ 2) ^ ((k : ℝ) / 2)) := by
  let w₀ : UnitSphere E := ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
  let b : OrthonormalBasis (Fin (k + 1)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hrank)
  let e : UnitSphere (EuclideanSpace ℝ (Fin (k + 1))) :=
    coordinateUnitSpherePoint (Fin.last k)
  rcases exists_linearIsometryEquiv_apply_eq (unitSphereMap b.repr w₀) e with
    ⟨r, hr⟩
  let f : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) := b.repr.trans r
  have hfw : unitSphereMap f w₀ = e := by
    apply Subtype.ext
    exact hr
  have hcoord (x : UnitSphere E) :
      ((unitSphereMap f x : UnitSphere (EuclideanSpace ℝ (Fin (k + 1)))).1.ofLp
          (Fin.last k)) = inner ℝ w x.1 := by
    calc
      _ = inner ℝ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ (Fin.last k))
          (f x.1) := by
        rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
        simp
      _ = inner ℝ (f w) (f x.1) := by
        have hfw' : f w =
            EuclideanSpace.basisFun (Fin (k + 1)) ℝ (Fin.last k) := by
          have := congrArg Subtype.val hfw
          simpa [f, w₀, e, coordinateUnitSpherePoint] using this
        rw [hfw']
      _ = inner ℝ w x.1 := f.inner_map_map w x.1
  have hpre : (unitSphereMap f) ⁻¹' unitSphereLastCap k a =
      unitSphereInnerCap w a := by
    ext x
    change (a ≤ (unitSphereMap f x).1.ofLp (Fin.last k) ↔
      a ≤ inner ℝ w x.1)
    rw [hcoord]
  calc
    (gaussianDirectionProbability u : Measure (UnitSphere E))
          (unitSphereInnerCap w a) =
        Measure.map (unitSphereMap f)
            (gaussianDirectionProbability u : Measure (UnitSphere E))
          (unitSphereLastCap k a) := by
      rw [Measure.map_apply (measurable_unitSphereMap f)
        (measurableSet_unitSphereLastCap k a), hpre]
    _ = (gaussianDirectionProbability (unitSphereMap f u) :
          Measure (UnitSphere (EuclideanSpace ℝ (Fin (k + 1)))))
          (unitSphereLastCap k a) := by
      have hmap := congrArg ProbabilityMeasure.toMeasure
        (gaussianDirectionProbability_map_unitSphereMap f u)
      have hmap' : Measure.map (unitSphereMap f)
          (gaussianDirectionProbability u : Measure (UnitSphere E)) =
          (gaussianDirectionProbability (unitSphereMap f u) :
            Measure (UnitSphere (EuclideanSpace ℝ (Fin (k + 1))))) := by
        simpa only [ProbabilityMeasure.toMeasure_map] using hmap
      rw [hmap']
    _ = (gaussianSphereProbability (k + 1) (Nat.succ_pos k) :
          Measure (UnitSphere (EuclideanSpace ℝ (Fin (k + 1)))))
          (unitSphereLastCap k a) := by
      rw [gaussianDirectionProbability_eq_gaussianSphereProbability]
    _ ≤ _ := gaussianSphereProbability_unitSphereLastCap_le k ha0 ha1

/-- Shrinking the normal vector can only shrink a positive spherical cap. -/
theorem gaussianDirectionProbability_unitSphereInnerCap_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (k : ℕ) (hrank : Module.finrank ℝ E = k + 1)
    (u : UnitSphere E) (w : E) (hw : ‖w‖ ≤ 1)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (gaussianDirectionProbability u : Measure (UnitSphere E))
        (unitSphereInnerCap w a) ≤
      ENNReal.ofReal ((1 / 2) * (1 - a ^ 2) ^ ((k : ℝ) / 2)) := by
  by_cases hw0 : w = 0
  · subst w
    have hempty : unitSphereInnerCap (0 : E) a = ∅ := by
      ext x
      simp [unitSphereInnerCap, not_le.mpr ha0]
    simp [hempty]
  · let w₀ : UnitSphere E :=
      ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (by
        simp [norm_smul, hw0])⟩
    have hwrepr : w = ‖w‖ • (w₀ : E) := by
      simp [w₀, smul_smul, hw0]
    have hsubset : unitSphereInnerCap w a ⊆
        unitSphereInnerCap (w₀ : E) a := by
      intro x hx
      change a ≤ inner ℝ w x.1 at hx
      change a ≤ inner ℝ (w₀ : E) x.1
      rw [hwrepr, inner_smul_left] at hx
      change a ≤ ‖w‖ * inner ℝ (w₀ : E) x.1 at hx
      have hinner_nonneg : 0 ≤ inner ℝ (w₀ : E) x.1 := by
        by_contra hneg
        have hnormpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        have : ‖w‖ * inner ℝ (w₀ : E) x.1 < 0 :=
          mul_neg_of_pos_of_neg hnormpos (lt_of_not_ge hneg)
        linarith
      have hmul : ‖w‖ * inner ℝ (w₀ : E) x.1 ≤
          1 * inner ℝ (w₀ : E) x.1 :=
        mul_le_mul_of_nonneg_right hw hinner_nonneg
      linarith
    exact (measure_mono hsubset).trans
      (gaussianDirectionProbability_unitSphereInnerCap_le_of_norm_eq_one
        k hrank u (w₀ : E)
          (mem_sphere_zero_iff_norm.mp w₀.property) ha0 ha1)

end EuclideanSphereCap

section CoordinateStabilizer

/-- The coordinate subspace spanned by the basis vectors indexed by `S`. -/
noncomputable def coordinateSubspace {n : ℕ} (S : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range (fun j : S ↦
    EuclideanSpace.basisFun (Fin n) ℝ (j : Fin n)))

/-- The unused-coordinate subspace. -/
noncomputable abbrev coordinateComplement {n : ℕ} (S : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (coordinateSubspace S)ᗮ

theorem finrank_coordinateSubspace {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank ℝ (coordinateSubspace S) = S.card := by
  classical
  unfold coordinateSubspace
  rw [show S.card = Fintype.card S by simp]
  apply finrank_span_eq_card
  exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.linearIndependent.comp
    (fun j : S ↦ (j : Fin n)) Subtype.val_injective

theorem finrank_coordinateComplement {n : ℕ} (S : Finset (Fin n)) :
    Module.finrank ℝ (coordinateComplement S) = n - S.card := by
  have hdim := (coordinateSubspace S).finrank_add_finrank_orthogonal
  rw [finrank_coordinateSubspace] at hdim
  simp only [finrank_euclideanSpace, Fintype.card_fin] at hdim
  apply Nat.eq_sub_of_add_eq
  simpa [Nat.add_comm] using hdim

/-- The closed subgroup of orthogonal matrices fixing the coordinates in `S`
pointwise. -/
theorem continuous_orthogonalSphereOrbit (n : ℕ)
    (x : UnitSphere (EuclideanSpace ℝ (Fin n))) :
    Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
      orthogonalSphereAction U x) := by
  apply Continuous.subtype_mk
  change Continuous (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
    (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) U.1 x.1)
  rw [show (fun U : Matrix.orthogonalGroup (Fin n) ℝ ↦
    (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) U.1 x.1) =
      fun U ↦ WithLp.toLp 2 (U.1.mulVec x.1.ofLp) by
    funext U
    rw [Matrix.toEuclideanCLM_toLp]]
  fun_prop

noncomputable def coordinateStabilizer {n : ℕ} (S : Finset (Fin n)) :
    ClosedSubgroup (Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier := {U | ∀ j ∈ S,
    orthogonalSphereAction U (coordinateUnitSpherePoint j) =
      coordinateUnitSpherePoint j}
  one_mem' := by simp
  mul_mem' := by
    intro U V hU hV j hj
    rw [← orthogonalSphereAction_mul, hV j hj, hU j hj]
  inv_mem' := by
    intro U hU j hj
    have h := orthogonalSphereAction_mul U⁻¹ U (coordinateUnitSpherePoint j)
    rw [hU j hj] at h
    simpa using h
  isClosed' := by
    let A : Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
      ⋂ j ∈ (S : Set (Fin n)),
        {U | orthogonalSphereAction U (coordinateUnitSpherePoint j) =
          coordinateUnitSpherePoint j}
    have hA : IsClosed A := by
      dsimp only [A]
      apply isClosed_biInter
      intro j hj
      exact isClosed_eq
        (continuous_orthogonalSphereOrbit n (coordinateUnitSpherePoint j)) continuous_const
    have heq : {U : Matrix.orthogonalGroup (Fin n) ℝ | ∀ j ∈ S,
        orthogonalSphereAction U (coordinateUnitSpherePoint j) =
          coordinateUnitSpherePoint j} = A := by
      ext U
      simp only [A, Set.mem_ofPred_eq, Set.mem_iInter]
      simp
    exact heq ▸ hA

theorem mem_coordinateStabilizer_iff {n : ℕ} {S : Finset (Fin n)}
    {U : Matrix.orthogonalGroup (Fin n) ℝ} :
    U ∈ coordinateStabilizer S ↔ ∀ j ∈ S,
      orthogonalSphereAction U (coordinateUnitSpherePoint j) =
        coordinateUnitSpherePoint j :=
  Iff.rfl

/-- Every element of the coordinate stabilizer fixes the entire exposed-coordinate
subspace pointwise. -/
theorem coordinateStabilizer_fix_coordinateSubspace {n : ℕ}
    {S : Finset (Fin n)} (U : coordinateStabilizer S)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ coordinateSubspace S) :
    orthogonalLinearIsometryEquiv (U : Matrix.orthogonalGroup (Fin n) ℝ) x = x := by
  classical
  change x ∈ Submodule.span ℝ (Set.range (fun j : S ↦
    EuclideanSpace.basisFun (Fin n) ℝ (j : Fin n))) at hx
  refine Submodule.span_induction
    (p := fun x _ ↦
      orthogonalLinearIsometryEquiv
        (U : Matrix.orthogonalGroup (Fin n) ℝ) x = x)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩
    have hfix := U.property j j.property
    have hfix' := congrArg Subtype.val hfix
    simpa [orthogonalSphereAction, unitSphereMap_coe,
      coordinateUnitSpherePoint] using hfix'
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro c x _ hx
    rw [map_smul, hx]

/-- Stabilizer elements preserve the unused-coordinate subspace. -/
theorem coordinateStabilizer_maps_coordinateComplement {n : ℕ}
    {S : Finset (Fin n)} (U : coordinateStabilizer S)
    (x : coordinateComplement S) :
    orthogonalLinearIsometryEquiv
        (U : Matrix.orthogonalGroup (Fin n) ℝ) x.1 ∈
      coordinateComplement S := by
  change orthogonalLinearIsometryEquiv
      (U : Matrix.orthogonalGroup (Fin n) ℝ) x.1 ∈
    (coordinateSubspace S)ᗮ
  rw [Submodule.mem_orthogonal]
  intro y hy
  let f := orthogonalLinearIsometryEquiv
    (U : Matrix.orthogonalGroup (Fin n) ℝ)
  have hfy : f.symm y = y := by
    apply f.injective
    rw [f.apply_symm_apply]
    exact (coordinateStabilizer_fix_coordinateSubspace U hy).symm
  calc
    inner ℝ y (f x.1) = inner ℝ (f (f.symm y)) (f x.1) := by rw [f.apply_symm_apply]
    _ = inner ℝ (f.symm y) x.1 := f.inner_map_map _ _
    _ = inner ℝ y x.1 := by rw [hfy]
    _ = 0 := (Submodule.mem_orthogonal (coordinateSubspace S) x.1).mp
      x.property y hy

/-- The induced linear isometry on the unused-coordinate subspace. -/
noncomputable def coordinateComplementLinearIsometryEquiv {n : ℕ}
    {S : Finset (Fin n)} (U : coordinateStabilizer S) :
    coordinateComplement S ≃ₗᵢ[ℝ] coordinateComplement S where
  toFun x := ⟨orthogonalLinearIsometryEquiv
    (U : Matrix.orthogonalGroup (Fin n) ℝ) x.1,
      coordinateStabilizer_maps_coordinateComplement U x⟩
  invFun x := ⟨orthogonalLinearIsometryEquiv
    ((U⁻¹ : coordinateStabilizer S) : Matrix.orthogonalGroup (Fin n) ℝ) x.1,
      coordinateStabilizer_maps_coordinateComplement U⁻¹ x⟩
  left_inv x := by
    apply Subtype.ext
    change orthogonalLinearIsometryEquiv
      ((U⁻¹ : coordinateStabilizer S) : Matrix.orthogonalGroup (Fin n) ℝ)
        (orthogonalLinearIsometryEquiv
          (U : Matrix.orthogonalGroup (Fin n) ℝ) x.1) = x.1
    rw [show ((U⁻¹ : coordinateStabilizer S) :
        Matrix.orthogonalGroup (Fin n) ℝ) =
      (U : Matrix.orthogonalGroup (Fin n) ℝ)⁻¹ by rfl, map_inv]
    exact (orthogonalLinearIsometryEquiv
      (U : Matrix.orthogonalGroup (Fin n) ℝ)).symm_apply_apply x.1
  right_inv x := by
    apply Subtype.ext
    change orthogonalLinearIsometryEquiv
      (U : Matrix.orthogonalGroup (Fin n) ℝ)
        (orthogonalLinearIsometryEquiv
          ((U⁻¹ : coordinateStabilizer S) :
            Matrix.orthogonalGroup (Fin n) ℝ) x.1) = x.1
    rw [show ((U⁻¹ : coordinateStabilizer S) :
        Matrix.orthogonalGroup (Fin n) ℝ) =
      (U : Matrix.orthogonalGroup (Fin n) ℝ)⁻¹ by rfl, map_inv]
    exact (orthogonalLinearIsometryEquiv
      (U : Matrix.orthogonalGroup (Fin n) ℝ)).apply_symm_apply x.1
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' c x := by
    apply Subtype.ext
    simp
  norm_map' x := by
    exact (orthogonalLinearIsometryEquiv
      (U : Matrix.orthogonalGroup (Fin n) ℝ)).norm_map x.1

instance coordinateStabilizerIsTopologicalGroup {n : ℕ}
    (S : Finset (Fin n)) : IsTopologicalGroup (coordinateStabilizer S) := by
  change IsTopologicalGroup (coordinateStabilizer S).toSubgroup
  infer_instance

/-- An unexposed coordinate basis vector, viewed in the unused-coordinate
subspace. -/
noncomputable def coordinateComplementBasisPoint {n : ℕ}
    {S : Finset (Fin n)} (i : Fin n) (hi : i ∉ S) :
    UnitSphere (coordinateComplement S) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  have he : e ∈ coordinateComplement S := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    change y ∈ Submodule.span ℝ (Set.range (fun j : S ↦
      EuclideanSpace.basisFun (Fin n) ℝ (j : Fin n))) at hy
    refine Submodule.span_induction
      (p := fun y _ ↦ inner ℝ y e = 0) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      have hji : (j : Fin n) ≠ i := by
        intro h
        apply hi
        simpa [h] using j.property
      rw [show e = EuclideanSpace.single i 1 by
        simp [e, EuclideanSpace.basisFun_apply]]
      change inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ (j : Fin n))
        (EuclideanSpace.single i 1) = 0
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      simp [hji]
    · simp
    · intro x y _ _ hx hy
      simp [inner_add_left, hx, hy]
    · intro c x _ hx
      simp [inner_smul_left, hx]
  exact ⟨⟨e, he⟩, mem_sphere_zero_iff_norm.2 (by simp [e])⟩

/-- The coordinate stabilizer action on the sphere in the unused-coordinate
subspace. -/
noncomputable def coordinateComplementSphereAction {n : ℕ}
    {S : Finset (Fin n)} (U : coordinateStabilizer S)
    (x : UnitSphere (coordinateComplement S)) :
    UnitSphere (coordinateComplement S) :=
  unitSphereMap (coordinateComplementLinearIsometryEquiv U) x

@[simp]
theorem coordinateComplementSphereAction_one {n : ℕ}
    {S : Finset (Fin n)} (x : UnitSphere (coordinateComplement S)) :
    coordinateComplementSphereAction (1 : coordinateStabilizer S) x = x := by
  apply Subtype.ext
  apply Subtype.ext
  change orthogonalLinearIsometryEquiv
    (1 : Matrix.orthogonalGroup (Fin n) ℝ) x.1.1 = x.1.1
  rw [map_one]
  rfl

theorem coordinateComplementSphereAction_mul {n : ℕ}
    {S : Finset (Fin n)} (U V : coordinateStabilizer S)
    (x : UnitSphere (coordinateComplement S)) :
    coordinateComplementSphereAction U
        (coordinateComplementSphereAction V x) =
      coordinateComplementSphereAction (U * V) x := by
  apply Subtype.ext
  apply Subtype.ext
  change orthogonalLinearIsometryEquiv
      (U : Matrix.orthogonalGroup (Fin n) ℝ)
        (orthogonalLinearIsometryEquiv
          (V : Matrix.orthogonalGroup (Fin n) ℝ) x.1.1) =
    orthogonalLinearIsometryEquiv
      ((U * V : coordinateStabilizer S) :
        Matrix.orthogonalGroup (Fin n) ℝ) x.1.1
  rw [show ((U * V : coordinateStabilizer S) :
      Matrix.orthogonalGroup (Fin n) ℝ) =
    (U : Matrix.orthogonalGroup (Fin n) ℝ) *
      (V : Matrix.orthogonalGroup (Fin n) ℝ) by rfl, map_mul]
  rfl

/-- The restricted stabilizer action is jointly continuous. -/
theorem continuous_coordinateComplementSphereAction {n : ℕ}
    (S : Finset (Fin n)) :
    Continuous (fun p : coordinateStabilizer S ×
        UnitSphere (coordinateComplement S) ↦
      coordinateComplementSphereAction p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun p : coordinateStabilizer S ×
      UnitSphere (coordinateComplement S) ↦
    (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        p.1.1.1 p.2.1.1)
  rw [show (fun p : coordinateStabilizer S ×
      UnitSphere (coordinateComplement S) ↦
    (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
        p.1.1.1 p.2.1.1) =
      fun p ↦ WithLp.toLp 2 (p.1.1.1.mulVec p.2.1.1.ofLp) by
    funext p
    rw [Matrix.toEuclideanCLM_toLp]]
  fun_prop

theorem measurable_coordinateComplementSphereAction {n : ℕ}
    (S : Finset (Fin n)) :
    Measurable (fun p : coordinateStabilizer S ×
        UnitSphere (coordinateComplement S) ↦
      coordinateComplementSphereAction p.1 p.2) :=
  (continuous_coordinateComplementSphereAction S).measurable

/-- The coordinate stabilizer acts transitively on the sphere in the unused
coordinate subspace.  A Householder reflection in the hyperplane orthogonal to
`x-y` maps `x` to `y` while fixing every exposed coordinate. -/
theorem coordinateComplementSphereAction_transitive {n : ℕ}
    {S : Finset (Fin n)}
    (x y : UnitSphere (coordinateComplement S)) :
    ∃ U : coordinateStabilizer S,
      y = coordinateComplementSphereAction U x := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (ℝ ∙ (x.1.1 - y.1.1))ᗮ
  let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n) := L.reflection
  have hnorm : ‖x.1.1‖ = ‖y.1.1‖ := by
    rw [show ‖x.1.1‖ = ‖x.1‖ by rfl, show ‖y.1.1‖ = ‖y.1‖ by rfl,
      mem_sphere_zero_iff_norm.mp x.property,
      mem_sphere_zero_iff_norm.mp y.property]
  have hf : f x.1.1 = y.1.1 := by
    exact Submodule.reflection_sub hnorm
  let U₀ : Matrix.orthogonalGroup (Fin n) ℝ :=
    orthogonalLinearIsometryEquiv.symm f
  have hU₀ : U₀ ∈ coordinateStabilizer S := by
    intro j hj
    apply Subtype.ext
    change orthogonalLinearIsometryEquiv U₀
      (EuclideanSpace.basisFun (Fin n) ℝ j) =
        EuclideanSpace.basisFun (Fin n) ℝ j
    rw [show orthogonalLinearIsometryEquiv U₀ = f by
      exact orthogonalLinearIsometryEquiv.apply_symm_apply f]
    apply Submodule.reflection_mem_subspace_eq_self
    change EuclideanSpace.basisFun (Fin n) ℝ j ∈ L
    rw [show L = (ℝ ∙ (x.1.1 - y.1.1))ᗮ by rfl,
      Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hej : EuclideanSpace.basisFun (Fin n) ℝ j ∈
        coordinateSubspace S := by
      apply Submodule.subset_span
      exact ⟨⟨j, hj⟩, rfl⟩
    have hxorth : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) x.1.1 = 0 :=
      (Submodule.mem_orthogonal (coordinateSubspace S) x.1.1).mp
        x.1.property _ hej
    have hyorth : inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ j) y.1.1 = 0 :=
      (Submodule.mem_orthogonal (coordinateSubspace S) y.1.1).mp
        y.1.property _ hej
    have hxorth' : inner ℝ x.1.1
        (EuclideanSpace.basisFun (Fin n) ℝ j) = 0 := by
      rw [real_inner_comm]
      exact hxorth
    have hyorth' : inner ℝ y.1.1
        (EuclideanSpace.basisFun (Fin n) ℝ j) = 0 := by
      rw [real_inner_comm]
      exact hyorth
    rw [inner_sub_left, hxorth', hyorth', sub_self]
  let U : coordinateStabilizer S := ⟨U₀, hU₀⟩
  refine ⟨U, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change y.1.1 = orthogonalLinearIsometryEquiv U₀ x.1.1
  rw [show orthogonalLinearIsometryEquiv U₀ = f by
    exact orthogonalLinearIsometryEquiv.apply_symm_apply f]
  exact hf.symm

theorem finrank_coordinateComplement_pos_of_not_mem {n : ℕ}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) :
    0 < Module.finrank ℝ (coordinateComplement S) := by
  rw [finrank_coordinateComplement]
  have hcard := Finset.card_le_card
    (Finset.subset_univ (insert i S))
  rw [Finset.card_insert_of_notMem hi] at hcard
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- A standard Gaussian in any positive-dimensional finite-dimensional real
inner-product space gives no mass to the origin. -/
theorem stdGaussian_singleton_zero_of_finrank_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hpos : 0 < Module.finrank ℝ E) :
    stdGaussian E ({0} : Set E) = 0 := by
  let f := (stdOrthonormalBasis ℝ E).repr
  have hpre : f ⁻¹' ({0} : Set (EuclideanSpace ℝ
      (Fin (Module.finrank ℝ E)))) = ({0} : Set E) := by
    ext x
    simp
  calc
    stdGaussian E ({0} : Set E) =
        stdGaussian E (f ⁻¹' ({0} : Set (EuclideanSpace ℝ
          (Fin (Module.finrank ℝ E))))) := by rw [hpre]
    _ = Measure.map f (stdGaussian E)
          ({0} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
      exact (Measure.map_apply f.continuous.measurable
        (measurableSet_singleton
          (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))).symm
    _ = stdGaussian (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          ({0} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
      rw [stdGaussian_map f]
    _ = 0 := stdGaussian_singleton_zero hpos

/-- The normalized-Gaussian law on the unused-coordinate sphere. -/
noncomputable def coordinateComplementGaussianProbability {n : ℕ}
    {S : Finset (Fin n)} (i : Fin n) (hi : i ∉ S) :
    ProbabilityMeasure (UnitSphere (coordinateComplement S)) :=
  gaussianDirectionProbability (coordinateComplementBasisPoint i hi)

/-- The unused-coordinate Gaussian sphere law is invariant under the coordinate
stabilizer. -/
theorem coordinateComplementGaussianProbability_invariant {n : ℕ}
    {S : Finset (Fin n)} (i : Fin n) (hi : i ∉ S)
    (U : coordinateStabilizer S) :
    (coordinateComplementGaussianProbability i hi).map
        (measurable_unitSphereMap
          (coordinateComplementLinearIsometryEquiv U)).aemeasurable =
      coordinateComplementGaussianProbability i hi := by
  rw [coordinateComplementGaussianProbability,
    gaussianDirectionProbability_map_unitSphereMap]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [gaussianDirectionProbability_toMeasure]
  exact map_gaussianDirection_eq_of_singleton_zero
    (stdGaussian (coordinateComplement S))
    (stdGaussian_singleton_zero_of_finrank_pos
      (finrank_coordinateComplement_pos_of_not_mem hi)) _ _

/-- Haar measure on the coordinate stabilizer sends any unexposed basis vector
to the normalized-Gaussian probability on the unused-coordinate sphere. -/
theorem coordinateStabilizerHaarOrbit_eq_gaussianProbability {n : ℕ}
    {S : Finset (Fin n)} (i : Fin n) (hi : i ∉ S) :
    haarOrbitProbability coordinateComplementSphereAction
        (measurable_coordinateComplementSphereAction S)
        (coordinateComplementBasisPoint i hi) =
      coordinateComplementGaussianProbability i hi := by
  symm
  apply probabilityMeasure_eq_haarOrbit_of_invariant
    coordinateComplementSphereAction
    (measurable_coordinateComplementSphereAction S)
    coordinateComplementSphereAction_mul
    (coordinateComplementBasisPoint i hi)
    (coordinateComplementSphereAction_transitive
      (coordinateComplementBasisPoint i hi))
  intro U
  change Measure.map
      (unitSphereMap (coordinateComplementLinearIsometryEquiv U))
      (coordinateComplementGaussianProbability i hi :
        Measure (UnitSphere (coordinateComplement S))) =
    (coordinateComplementGaussianProbability i hi :
      Measure (UnitSphere (coordinateComplement S)))
  have h := congrArg ProbabilityMeasure.toMeasure
    (coordinateComplementGaussianProbability_invariant i hi U)
  simpa only [ProbabilityMeasure.toMeasure_map] using h

/-- The Riesz normal in the unused-coordinate subspace for the `i`th diagonal
entry after a fixed left factor `U`. -/
noncomputable def diagonalCapNormal {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (U : OrthogonalMatrix n) : coordinateComplement S :=
  (coordinateComplement S).orthogonalProjectionOnto
    ((orthogonalLinearIsometryEquiv U).symm
      (EuclideanSpace.basisFun (Fin n) ℝ i))

theorem norm_diagonalCapNormal_le_one {n : ℕ} (S : Finset (Fin n))
    (i : Fin n) (U : OrthogonalMatrix n) :
    ‖diagonalCapNormal S i U‖ ≤ 1 := by
  calc
    ‖diagonalCapNormal S i U‖ ≤
        ‖(orthogonalLinearIsometryEquiv U).symm
          (EuclideanSpace.basisFun (Fin n) ℝ i)‖ :=
      (coordinateComplement S).norm_orthogonalProjectionOnto_apply_le _
    _ = ‖EuclideanSpace.basisFun (Fin n) ℝ i‖ :=
      (orthogonalLinearIsometryEquiv U).symm.norm_map _
    _ = 1 := by simp

/-- Right multiplication by the coordinate stabilizer preserves every exposed
diagonal entry. -/
theorem diagonal_entry_mul_coordinateStabilizer {n : ℕ}
    {S : Finset (Fin n)} (U : OrthogonalMatrix n)
    (V : coordinateStabilizer S) {j : Fin n} (hj : j ∈ S) :
    (U * (V : OrthogonalMatrix n)).1 j j = U.1 j j := by
  have hcol : orthogonalColumnOnSphere j (U * (V : OrthogonalMatrix n)) =
      orthogonalColumnOnSphere j U := by
    rw [orthogonalColumnOnSphere, ← orthogonalSphereAction_mul,
      V.property j hj]
    rfl
  have h := congrArg (fun x : UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
    x.1.ofLp j) hcol
  simpa using h

theorem mem_diagonalCapEvent_mul_coordinateStabilizer_iff {n : ℕ}
    {S : Finset (Fin n)} {a : ℝ} (U : OrthogonalMatrix n)
    (V : coordinateStabilizer S) :
    U * (V : OrthogonalMatrix n) ∈ diagonalCapEvent S a ↔
      U ∈ diagonalCapEvent S a := by
  constructor
  · intro h j hj
    simpa [diagonal_entry_mul_coordinateStabilizer U V hj] using h j hj
  · intro h j hj
    simpa [diagonal_entry_mul_coordinateStabilizer U V hj] using h j hj

/-- The new diagonal entry is the inner-product cap functional on the
stabilizer orbit in the unused-coordinate sphere. -/
theorem diagonal_entry_mul_eq_inner_diagonalCapNormal {n : ℕ}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (U : OrthogonalMatrix n) (V : coordinateStabilizer S) :
    (U * (V : OrthogonalMatrix n)).1 i i =
      inner ℝ (diagonalCapNormal S i U)
        (coordinateComplementSphereAction V
          (coordinateComplementBasisPoint i hi)).1 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  let z : coordinateComplement S :=
    (coordinateComplementSphereAction V
      (coordinateComplementBasisPoint i hi)).1
  let fU := orthogonalLinearIsometryEquiv U
  let fV := orthogonalLinearIsometryEquiv (V : OrthogonalMatrix n)
  have hz : (z : EuclideanSpace ℝ (Fin n)) = fV e := by
    rfl
  have hentry : (U * (V : OrthogonalMatrix n)).1 i i =
      (fU (fV e)).ofLp i := by
    change (U.1 * (V : OrthogonalMatrix n).1) i i =
      ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) U.1
        ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
            (V : OrthogonalMatrix n).1 e)).ofLp i
    rw [Matrix.toEuclideanCLM_toLp, Matrix.toEuclideanCLM_toLp]
    simp [EuclideanSpace.basisFun_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct]
  rw [hentry]
  calc
    (fU (fV e)).ofLp i = inner ℝ e (fU (fV e)) := by
      exact (EuclideanSpace.basisFun_inner (Fin n) ℝ (fU (fV e)) i).symm
    _ = inner ℝ (fU.symm e) (fV e) := by
      rw [real_inner_comm, fU.inner_map_eq_flip, real_inner_comm]
    _ = inner ℝ (diagonalCapNormal S i U) z := by
      change inner ℝ (fU.symm e) (fV e) =
        inner ℝ ((coordinateComplement S).orthogonalProjectionOnto
          (fU.symm e)) z
      rw [← hz]
      exact ((coordinateComplement S).inner_orthogonalProjectionOnto_eq_of_mem_right
        z (fU.symm e)).symm

/-- For each fixed left factor, averaging the next diagonal constraint over the
right coordinate stabilizer costs exactly the spherical-cap factor. -/
theorem haarProbability_coordinateStabilizer_diagonalCap_le {n : ℕ}
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (U : OrthogonalMatrix n) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (haarProbability (coordinateStabilizer S) :
        Measure (coordinateStabilizer S))
        {V | a ≤ (U * (V : OrthogonalMatrix n)).1 i i} ≤
      ENNReal.ofReal (oneColumnCapFactor n S.card a) := by
  let k := n - S.card - 1
  have hcard : S.card + 1 ≤ n := by
    have h := Finset.card_le_card (Finset.subset_univ (insert i S))
    rw [Finset.card_insert_of_notMem hi] at h
    simpa using h
  have hrank : Module.finrank ℝ (coordinateComplement S) = k + 1 := by
    rw [finrank_coordinateComplement]
    dsimp only [k]
    omega
  let e := coordinateComplementBasisPoint i hi
  let w := diagonalCapNormal S i U
  have hset : {V : coordinateStabilizer S |
        a ≤ (U * (V : OrthogonalMatrix n)).1 i i} =
      (fun V : coordinateStabilizer S ↦
        coordinateComplementSphereAction V e) ⁻¹'
        unitSphereInnerCap w a := by
    ext V
    change (a ≤ (U * (V : OrthogonalMatrix n)).1 i i ↔
      a ≤ inner ℝ w
        (coordinateComplementSphereAction V e).1)
    rw [diagonal_entry_mul_eq_inner_diagonalCapNormal hi]
  calc
    (haarProbability (coordinateStabilizer S) :
          Measure (coordinateStabilizer S))
        {V | a ≤ (U * (V : OrthogonalMatrix n)).1 i i} =
      (haarOrbitProbability coordinateComplementSphereAction
          (measurable_coordinateComplementSphereAction S) e :
        Measure (UnitSphere (coordinateComplement S)))
          (unitSphereInnerCap w a) := by
      rw [haarOrbitProbability_toMeasure, Measure.map_apply]
      · exact congrArg
          (haarProbability (coordinateStabilizer S) :
            Measure (coordinateStabilizer S)) hset
      · exact measurable_haarOrbit coordinateComplementSphereAction
          (measurable_coordinateComplementSphereAction S) e
      · exact measurableSet_unitSphereInnerCap w a
    _ = (coordinateComplementGaussianProbability i hi :
          Measure (UnitSphere (coordinateComplement S)))
          (unitSphereInnerCap w a) := by
      rw [coordinateStabilizerHaarOrbit_eq_gaussianProbability]
    _ ≤ ENNReal.ofReal
          ((1 / 2) * (1 - a ^ 2) ^ ((k : ℝ) / 2)) := by
      exact gaussianDirectionProbability_unitSphereInnerCap_le
        k hrank e w (norm_diagonalCapNormal_le_one S i U) ha0 ha1
    _ = ENNReal.ofReal (oneColumnCapFactor n S.card a) := by
      congr 1
      unfold oneColumnCapFactor
      have hkcast : (k : ℝ) = (n : ℝ) - (S.card : ℝ) - 1 := by
        dsimp only [k]
        rw [Nat.cast_sub (by omega : 1 ≤ n - S.card),
          Nat.cast_sub (by omega : S.card ≤ n)]
        push_cast
        ring
      rw [hkcast]

theorem mem_diagonalCapEvent_insert_iff {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) (a : ℝ) (U : OrthogonalMatrix n) :
    U ∈ diagonalCapEvent (insert i S) a ↔
      a ≤ U.1 i i ∧ U ∈ diagonalCapEvent S a := by
  simp [diagonalCapEvent]

/-- The one-step diagonal-cap estimate, obtained by averaging over the compact
right stabilizer and applying Tonelli. -/
theorem haarProbability_diagonalCapEvent_insert_le {n : ℕ}
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (diagonalCapEvent (insert i S) a) ≤
      ENNReal.ofReal (oneColumnCapFactor n S.card a) *
        (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
          (diagonalCapEvent S a) := by
  let μ : Measure (OrthogonalMatrix n) :=
    haarProbability (OrthogonalMatrix n)
  let ν : Measure (coordinateStabilizer S) :=
    haarProbability (coordinateStabilizer S)
  let E : Set (OrthogonalMatrix n) := diagonalCapEvent (insert i S) a
  let B : Set (OrthogonalMatrix n) := diagonalCapEvent S a
  let A : Set (OrthogonalMatrix n × coordinateStabilizer S) :=
    {p | p.1 * (p.2 : OrthogonalMatrix n) ∈ E}
  have hmul : Measurable (fun p : OrthogonalMatrix n × coordinateStabilizer S ↦
      p.1 * (p.2 : OrthogonalMatrix n)) := by
    exact (show Continuous (fun p : OrthogonalMatrix n × coordinateStabilizer S ↦
      p.1 * (p.2 : OrthogonalMatrix n)) by fun_prop).measurable
  have hE : MeasurableSet E := measurableSet_diagonalCapEvent _ _
  have hB : MeasurableSet B := measurableSet_diagonalCapEvent _ _
  have hA : MeasurableSet A := by
    exact hE.preimage hmul
  have hprod_eq : (μ.prod ν) A = μ E := by
    rw [Measure.prod_apply_symm hA]
    have hslice (V : coordinateStabilizer S) :
        μ ((fun U : OrthogonalMatrix n ↦ (U, V)) ⁻¹' A) = μ E := by
      change μ ((fun U : OrthogonalMatrix n ↦
        U * (V : OrthogonalMatrix n)) ⁻¹' E) = μ E
      calc
        μ ((fun U : OrthogonalMatrix n ↦
              U * (V : OrthogonalMatrix n)) ⁻¹' E) =
            Measure.map (fun U : OrthogonalMatrix n ↦
              U * (V : OrthogonalMatrix n)) μ E := by
          rw [Measure.map_apply (measurable_mul_const (V : OrthogonalMatrix n)) hE]
        _ = μ E := by
          dsimp only [μ]
          rw [haarProbability_map_mul_right (OrthogonalMatrix n)
            (V : OrthogonalMatrix n)]
    simp_rw [hslice, lintegral_const]
    have hνuniv : ν univ = 1 := measure_univ
    rw [hνuniv, mul_one]
  rw [← show μ E =
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
        (diagonalCapEvent (insert i S) a) by rfl]
  rw [← hprod_eq, Measure.prod_apply hA]
  calc
    (∫⁻ U, ν (Prod.mk U ⁻¹' A) ∂μ) ≤
        ∫⁻ U, B.indicator
          (fun _ ↦ ENNReal.ofReal (oneColumnCapFactor n S.card a)) U ∂μ := by
      apply lintegral_mono
      intro U
      by_cases hUB : U ∈ B
      · rw [Set.indicator_of_mem hUB]
        have hslice : Prod.mk U ⁻¹' A =
            {V : coordinateStabilizer S |
              a ≤ (U * (V : OrthogonalMatrix n)).1 i i} := by
          ext V
          change (U * (V : OrthogonalMatrix n) ∈ E ↔
            a ≤ (U * (V : OrthogonalMatrix n)).1 i i)
          rw [show E = diagonalCapEvent (insert i S) a by rfl,
            mem_diagonalCapEvent_insert_iff]
          constructor
          · exact fun h ↦ h.1
          · intro hcap
            exact ⟨hcap,
              (mem_diagonalCapEvent_mul_coordinateStabilizer_iff U V).mpr hUB⟩
        change ν (Prod.mk U ⁻¹' A) ≤
          ENNReal.ofReal (oneColumnCapFactor n S.card a)
        rw [hslice]
        exact haarProbability_coordinateStabilizer_diagonalCap_le
          hi U ha0 ha1
      · rw [Set.indicator_of_notMem hUB]
        have hslice : Prod.mk U ⁻¹' A = ∅ := by
          ext V
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hUE
          have hUS : U * (V : OrthogonalMatrix n) ∈
              diagonalCapEvent S a := by
            exact (mem_diagonalCapEvent_insert_iff S i a _).mp hUE |>.2
          exact hUB ((mem_diagonalCapEvent_mul_coordinateStabilizer_iff U V).mp hUS)
        change ν (Prod.mk U ⁻¹' A) ≤ 0
        rw [hslice]
        simp
    _ = ∫⁻ _ in B, ENNReal.ofReal
          (oneColumnCapFactor n S.card a) ∂μ := by
      rw [lintegral_indicator hB]
    _ = ENNReal.ofReal (oneColumnCapFactor n S.card a) * μ B :=
      setLIntegral_const B _
    _ = ENNReal.ofReal (oneColumnCapFactor n S.card a) *
        (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
          (diagonalCapEvent S a) := by rfl

/-- **Conditional Haar-column cap theorem.**  The previously isolated one-step
hypothesis holds for normalized Haar measure on the real orthogonal group. -/
theorem orthogonalHaar_hasOneStepHaarColumnCapBound {n : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasOneStepHaarColumnCapBound
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) a := by
  intro S i hi
  exact haarProbability_diagonalCapEvent_insert_le S i hi ha0 ha1

/-- The fully iterated Haar-column cap product bound, now unconditional. -/
theorem orthogonalHaar_hasHaarColumnCapBound {n : ℕ}
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasHaarColumnCapBound
      (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n)) a :=
  hasHaarColumnCapBound_of_oneStep
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
    ha0 ha1 (orthogonalHaar_hasOneStepHaarColumnCapBound ha0 ha1)

end CoordinateStabilizer

end RotationMixing

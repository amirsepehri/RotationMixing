import RotationMixing.Haar
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian directions and Haar measure on the sphere

This file constructs the probability law of a normalized standard Gaussian on a
unit sphere.  The normalization is totalized at the origin, and the resulting law
is shown to be independent of that arbitrary value and equivariant under linear
isometries.  We also prove a generic uniqueness theorem for invariant probability
measures on a transitive compact-group space, by averaging over normalized Haar
measure.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace RotationMixing

/-- The unit sphere in a real normed space. -/
abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

section Direction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize a nonzero vector to the unit sphere, with an arbitrary prescribed
value at the origin. -/
noncomputable def gaussianDirection (u : UnitSphere E) (x : E) : UnitSphere E :=
  by
    classical
    exact if hx : x = 0 then u
      else ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by simp [norm_smul, hx])⟩

@[simp]
theorem gaussianDirection_zero (u : UnitSphere E) : gaussianDirection u 0 = u := by
  simp [gaussianDirection]

@[simp]
theorem gaussianDirection_apply_ne_zero (u : UnitSphere E) {x : E} (hx : x ≠ 0) :
    (gaussianDirection u x : E) = ‖x‖⁻¹ • x := by
  simp [gaussianDirection, hx]

variable [MeasurableSpace E] [BorelSpace E]

/-- The totalized normalization map is Borel measurable. -/
theorem measurable_gaussianDirection (u : UnitSphere E) :
    Measurable (gaussianDirection u) := by
  apply measurable_of_measurable_on_compl_singleton 0
  rw [show {x : E | x ≠ 0} = ({0}ᶜ : Set E) by ext; simp]
  have hhome : Measurable (fun x : ({0}ᶜ : Set E) ↦
      ((homeomorphUnitSphereProd E x).1 : UnitSphere E)) :=
    measurable_fst.comp (homeomorphUnitSphereProd E).measurable
  convert hhome using 1
  funext x
  apply Subtype.ext
  have hx : (x : E) ≠ 0 := by
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using x.property
  simp [gaussianDirection, homeomorphUnitSphereProd_apply_fst_coe, hx]

omit [BorelSpace E] in
/-- If the source measure gives no mass to the origin, the totalized direction law
does not depend on the chosen value there. -/
theorem map_gaussianDirection_eq_of_singleton_zero
    (μ : Measure E) (hμ : μ ({0} : Set E) = 0) (u v : UnitSphere E) :
    μ.map (gaussianDirection u) = μ.map (gaussianDirection v) := by
  apply Measure.map_congr
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff, Set.ofPred_eq_eq_singleton] using hμ
  filter_upwards [hne] with x hx
  simp [gaussianDirection, hx]

end Direction

section GaussianDirectionLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The direction of a standard Gaussian, regarded as a probability measure on the
unit sphere.  Its value at the null origin is specified by `u`. -/
noncomputable def gaussianDirectionProbability (u : UnitSphere E) :
    ProbabilityMeasure (UnitSphere E) :=
  ProbabilityMeasure.map (⟨stdGaussian E, inferInstance⟩ : ProbabilityMeasure E)
    (measurable_gaussianDirection u).aemeasurable

@[simp]
theorem gaussianDirectionProbability_toMeasure (u : UnitSphere E) :
    (gaussianDirectionProbability u : Measure (UnitSphere E)) =
      (stdGaussian E).map (gaussianDirection u) :=
  rfl

end GaussianDirectionLaw

section LinearIsometry

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A linear isometry equivalence restricts to the unit spheres. -/
def unitSphereMap (f : E ≃ₗᵢ[ℝ] F) : UnitSphere E → UnitSphere F :=
  fun x ↦ ⟨f x, mem_sphere_zero_iff_norm.2 <| by
    rw [f.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property⟩

@[simp]
theorem unitSphereMap_coe (f : E ≃ₗᵢ[ℝ] F) (x : UnitSphere E) :
    (unitSphereMap f x : F) = f x :=
  rfl

theorem continuous_unitSphereMap (f : E ≃ₗᵢ[ℝ] F) : Continuous (unitSphereMap f) := by
  exact (f.continuous.comp continuous_subtype_val).subtype_mk _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]

theorem measurable_unitSphereMap (f : E ≃ₗᵢ[ℝ] F) : Measurable (unitSphereMap f) :=
  (continuous_unitSphereMap f).measurable

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- Normalization commutes with a linear isometry. -/
theorem unitSphereMap_gaussianDirection (f : E ≃ₗᵢ[ℝ] F)
    (u : UnitSphere E) (x : E) :
    unitSphereMap f (gaussianDirection u x) =
      gaussianDirection (unitSphereMap f u) (f x) := by
  by_cases hx : x = 0
  · subst x
    simp [unitSphereMap]
  · apply Subtype.ext
    simp [gaussianDirection, unitSphereMap, hx, map_smul, f.norm_map]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The normalized-Gaussian direction law is equivariant under every linear
isometry equivalence. -/
theorem gaussianDirectionProbability_map_unitSphereMap
    (f : E ≃ₗᵢ[ℝ] F) (u : UnitSphere E) :
    (gaussianDirectionProbability u).map
        (measurable_unitSphereMap f).aemeasurable =
      gaussianDirectionProbability (unitSphereMap f u) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  simp only [gaussianDirectionProbability_toMeasure]
  calc
    Measure.map (unitSphereMap f) (Measure.map (gaussianDirection u) (stdGaussian E)) =
        Measure.map (unitSphereMap f ∘ gaussianDirection u) (stdGaussian E) :=
      Measure.map_map (measurable_unitSphereMap f) (measurable_gaussianDirection u)
    _ = Measure.map (gaussianDirection (unitSphereMap f u) ∘ f) (stdGaussian E) := by
      apply Measure.map_congr
      filter_upwards with x
      exact unitSphereMap_gaussianDirection f u x
    _ = Measure.map (gaussianDirection (unitSphereMap f u))
        (Measure.map f (stdGaussian E)) :=
      (Measure.map_map (measurable_gaussianDirection (unitSphereMap f u))
        f.continuous.measurable).symm
    _ = Measure.map (gaussianDirection (unitSphereMap f u)) (stdGaussian F) := by
      rw [stdGaussian_map f]

end LinearIsometry

section EuclideanGaussianDirection

/-- In positive dimension, a standard Euclidean Gaussian assigns zero mass to the
origin. -/
theorem stdGaussian_singleton_zero {n : ℕ} (hn : 0 < n) :
    stdGaussian (EuclideanSpace ℝ (Fin n))
        ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  let i : Fin n := ⟨0, hn⟩
  have hp : MeasurePreserving
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) (gaussianReal 0 1) := by
    simpa using
      (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin n)))
        (S := (1 : Matrix (Fin n) (Fin n) ℝ))
        (i := i) Matrix.PosSemidef.one)
  have hsubset : ({0} : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) ⁻¹' ({0} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_singleton_iff] at hx ⊢
    subst x
    rfl
  apply le_zero_iff.mp
  calc
    stdGaussian (EuclideanSpace ℝ (Fin n))
          ({0} : Set (EuclideanSpace ℝ (Fin n))) ≤
        stdGaussian (EuclideanSpace ℝ (Fin n))
          ((fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) ⁻¹' ({0} : Set ℝ)) :=
      measure_mono hsubset
    _ = gaussianReal 0 1 ({0} : Set ℝ) :=
      hp.measure_preimage (measurableSet_singleton (0 : ℝ)).nullMeasurableSet
    _ = 0 := by
      rw [gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero]
      simp

/-- A coordinate basis vector as a point of the Euclidean unit sphere. -/
noncomputable def coordinateUnitSpherePoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) : UnitSphere (EuclideanSpace ℝ ι) :=
  ⟨EuclideanSpace.basisFun ι ℝ i, mem_sphere_zero_iff_norm.2 (by simp)⟩

/-- The first coordinate basis vector, available in positive dimension. -/
noncomputable def standardUnitSpherePoint {n : ℕ} (hn : 0 < n) :
    UnitSphere (EuclideanSpace ℝ (Fin n)) :=
  coordinateUnitSpherePoint ⟨0, hn⟩

/-- The canonical normalized-standard-Gaussian probability law on a positive-dimensional
Euclidean unit sphere. -/
noncomputable def gaussianSphereProbability (n : ℕ) (hn : 0 < n) :
    ProbabilityMeasure (UnitSphere (EuclideanSpace ℝ (Fin n))) :=
  gaussianDirectionProbability (standardUnitSpherePoint hn)

/-- In positive Euclidean dimension, the Gaussian direction probability is independent
of its totalization value at the origin. -/
theorem gaussianDirectionProbability_eq_gaussianSphereProbability
    {n : ℕ} (hn : 0 < n) (u : UnitSphere (EuclideanSpace ℝ (Fin n))) :
    gaussianDirectionProbability u = gaussianSphereProbability n hn := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [gaussianDirectionProbability_toMeasure, gaussianSphereProbability]
  exact map_gaussianDirection_eq_of_singleton_zero _
    (stdGaussian_singleton_zero hn) _ _

/-- The Gaussian direction law is invariant under all Euclidean linear isometries. -/
theorem gaussianSphereProbability_map_unitSphereMap
    {n : ℕ} (hn : 0 < n)
    (f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (gaussianSphereProbability n hn).map
        (measurable_unitSphereMap f).aemeasurable =
      gaussianSphereProbability n hn := by
  rw [gaussianSphereProbability,
    gaussianDirectionProbability_map_unitSphereMap]
  exact gaussianDirectionProbability_eq_gaussianSphereProbability hn _

end EuclideanGaussianDirection

section TransitiveHaarAction

variable (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]

/-- Normalized Haar probability on a compact group is also invariant under right
multiplication.  This follows from left-Haar uniqueness. -/
theorem haarProbability_map_mul_right (g : G) :
    Measure.map (fun h : G ↦ h * g) (haarProbability G : Measure G) =
      (haarProbability G : Measure G) := by
  let ν : ProbabilityMeasure G :=
    (haarProbability G).map (measurable_mul_const g).aemeasurable
  have hνinv : Measure.IsMulLeftInvariant (ν : Measure G) := by
    change Measure.IsMulLeftInvariant
      (Measure.map (fun h : G ↦ h * g) (haarProbability G : Measure G))
    infer_instance
  let _ : Measure.IsMulLeftInvariant (ν : Measure G) := hνinv
  have hν : ν = haarProbability G :=
    probabilityMeasure_eq_haarProbability_of_isMulLeftInvariant G ν
  exact congrArg ProbabilityMeasure.toMeasure hν

variable {G} {X : Type*} [MeasurableSpace X]

omit [Group G] [TopologicalSpace G] [CompactSpace G] [BorelSpace G]
    [IsTopologicalGroup G] in
/-- Measurability of an orbit map follows from joint measurability of the action. -/
theorem measurable_haarOrbit (act : G → X → X)
    (hact : Measurable (fun p : G × X ↦ act p.1 p.2)) (x₀ : X) :
    Measurable (fun g : G ↦ act g x₀) := by
  simpa only [Function.comp_def] using
    hact.comp (show Measurable (fun g : G ↦ (g, x₀)) by measurability)

/-- The pushforward of normalized Haar measure along an orbit map. -/
noncomputable def haarOrbitProbability (act : G → X → X)
    (hact : Measurable (fun p : G × X ↦ act p.1 p.2)) (x₀ : X) :
    ProbabilityMeasure X :=
  (haarProbability G).map (measurable_haarOrbit act hact x₀).aemeasurable

@[simp]
theorem haarOrbitProbability_toMeasure (act : G → X → X)
    (hact : Measurable (fun p : G × X ↦ act p.1 p.2)) (x₀ : X) :
    (haarOrbitProbability act hact x₀ : Measure X) =
      Measure.map (fun g : G ↦ act g x₀) (haarProbability G : Measure G) :=
  rfl

/-- An invariant probability measure on a measurably transitive compact-group space
is the pushforward of Haar measure along any orbit.

The proof applies Tonelli to Haar measure times the candidate probability.  In the
group variable, invariance of the candidate makes the integral constant; in the
space variable, transitivity and right invariance of Haar make it the orbit law. -/
theorem probabilityMeasure_eq_haarOrbit_of_invariant
    (act : G → X → X)
    (hact : Measurable (fun p : G × X ↦ act p.1 p.2))
    (hmul : ∀ g h x, act g (act h x) = act (g * h) x)
    (x₀ : X) (htrans : ∀ x : X, ∃ g : G, x = act g x₀)
    (μ : ProbabilityMeasure X)
    (hinv : ∀ g : G, Measure.map (act g) (μ : Measure X) = μ) :
    μ = haarOrbitProbability act hact x₀ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [haarOrbitProbability_toMeasure]
  have hactg (g : G) : Measurable (act g) := by
    simpa only [Function.comp_def] using
      hact.comp (show Measurable (fun x : X ↦ (g, x)) by measurability)
  have horbit : Measurable (fun g : G ↦ act g x₀) :=
    measurable_haarOrbit act hact x₀
  apply Measure.ext
  intro s hs
  let A : Set (G × X) := (fun p : G × X ↦ act p.1 p.2) ⁻¹' s
  have hA : MeasurableSet A := hs.preimage hact
  have hleft : ((haarProbability G : Measure G).prod (μ : Measure X)) A =
      (μ : Measure X) s := by
    rw [Measure.prod_apply hA]
    have hslice (g : G) :
        (μ : Measure X) (Prod.mk g ⁻¹' A) = (μ : Measure X) s := by
      calc
        (μ : Measure X) (Prod.mk g ⁻¹' A) =
            Measure.map (act g) (μ : Measure X) s := by
          rw [Measure.map_apply (hactg g) hs]
          rfl
        _ = (μ : Measure X) s := by rw [hinv g]
    simp_rw [hslice, lintegral_const]
    have hHuniv : (haarProbability G : Measure G) univ = 1 := measure_univ
    rw [hHuniv, mul_one]
  have hright : ((haarProbability G : Measure G).prod (μ : Measure X)) A =
      Measure.map (fun g : G ↦ act g x₀) (haarProbability G : Measure G) s := by
    rw [Measure.prod_apply_symm hA]
    have hslice (x : X) :
        (haarProbability G : Measure G) ((fun g : G ↦ (g, x)) ⁻¹' A) =
          Measure.map (fun g : G ↦ act g x₀) (haarProbability G : Measure G) s := by
      rcases htrans x with ⟨h, rfl⟩
      have hset : ((fun g : G ↦ (g, act h x₀)) ⁻¹' A) =
          (fun g : G ↦ g * h) ⁻¹' ((fun g : G ↦ act g x₀) ⁻¹' s) := by
        ext g
        simp only [A, mem_preimage]
        rw [hmul]
      rw [hset]
      calc
        (haarProbability G : Measure G)
              ((fun g : G ↦ g * h) ⁻¹' ((fun g : G ↦ act g x₀) ⁻¹' s)) =
            Measure.map (fun g : G ↦ g * h) (haarProbability G : Measure G)
              ((fun g : G ↦ act g x₀) ⁻¹' s) := by
          rw [Measure.map_apply (measurable_mul_const h) (hs.preimage horbit)]
        _ = (haarProbability G : Measure G) ((fun g : G ↦ act g x₀) ⁻¹' s) := by
          rw [haarProbability_map_mul_right G h]
        _ = Measure.map (fun g : G ↦ act g x₀) (haarProbability G : Measure G) s := by
          rw [Measure.map_apply horbit hs]
    simp_rw [hslice, lintegral_const]
    have hμuniv : (μ : Measure X) univ = 1 := measure_univ
    rw [hμuniv, mul_one]
  exact hleft.symm.trans hright

end TransitiveHaarAction

section SphereTransitivity

/-- Any two points of a finite-dimensional real unit sphere are related by a linear
isometry equivalence.  A reflection in the line spanned by their sum works, with
negation handling the antipodal case. -/
theorem exists_linearIsometryEquiv_apply_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x y : UnitSphere E) :
    ∃ f : E ≃ₗᵢ[ℝ] E, f x = y := by
  by_cases hxy : (x : E) + y = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -(x : E) = y
    rw [neg_eq_iff_add_eq_zero]
    exact hxy
  · let K : Submodule ℝ E := ℝ ∙ ((x : E) + y)
    refine ⟨K.reflection, ?_⟩
    rw [Submodule.reflection_singleton_apply]
    have hxnorm : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    have hynorm : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    have hnormsq : ‖(x : E) + y‖ ^ 2 =
        2 * inner ℝ ((x : E) + y) (x : E) := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
        hxnorm, hynorm]
      simp only [one_pow]
      rw [real_inner_comm (x : E) y]
      ring
    have hinner_ne : inner ℝ ((x : E) + y) (x : E) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hnormsq
      have hnormzero : ‖(x : E) + y‖ = 0 := by
        nlinarith [norm_nonneg ((x : E) + y)]
      exact hxy (norm_eq_zero.mp hnormzero)
    change 2 • (inner ℝ ((x : E) + y) (x : E) /
      ‖(x : E) + y‖ ^ 2) • ((x : E) + y) - x = y
    have hcoeff : (2 : ℝ) * (inner ℝ ((x : E) + y) (x : E) /
        ‖(x : E) + y‖ ^ 2) = 1 := by
      rw [hnormsq]
      field_simp
    rw [two_nsmul, ← add_smul]
    have hcoeff' : (inner ℝ ((x : E) + y) (x : E) /
        ‖(x : E) + y‖ ^ 2) +
        inner ℝ ((x : E) + y) (x : E) /
          ‖(x : E) + y‖ ^ 2 = 1 := by
      linarith
    rw [hcoeff', one_smul]
    module

end SphereTransitivity

section OrthogonalAction

/-- Forget the additive and scalar structure of the star-algebra equivalence between
matrices and continuous endomorphisms. -/
noncomputable def matrixToEuclideanCLMStarEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℝ ≃⋆* (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) where
  toEquiv := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)).toEquiv
  map_mul' := map_mul (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι))
  map_star' := map_star (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι))

/-- Orthogonal matrices are multiplicatively equivalent to Euclidean linear isometry
equivalences. -/
noncomputable def orthogonalLinearIsometryEquiv
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.orthogonalGroup ι ℝ ≃*
      (EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :=
  (Unitary.mapEquiv (matrixToEuclideanCLMStarEquiv (ι := ι))).toMulEquiv.trans
    Unitary.linearIsometryEquiv

@[simp]
theorem orthogonalLinearIsometryEquiv_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) (x : EuclideanSpace ℝ ι) :
    orthogonalLinearIsometryEquiv U x =
      (Matrix.toEuclideanCLM : Matrix ι ι ℝ ≃⋆ₐ[ℝ]
        (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) U.1 x := by
  rfl

/-- The natural action of an orthogonal matrix on the Euclidean unit sphere. -/
noncomputable def orthogonalSphereAction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.orthogonalGroup ι ℝ) (x : UnitSphere (EuclideanSpace ℝ ι)) :
    UnitSphere (EuclideanSpace ℝ ι) :=
  unitSphereMap (orthogonalLinearIsometryEquiv U) x

@[simp]
theorem orthogonalSphereAction_one
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : UnitSphere (EuclideanSpace ℝ ι)) :
    orthogonalSphereAction (1 : Matrix.orthogonalGroup ι ℝ) x = x := by
  change unitSphereMap (orthogonalLinearIsometryEquiv 1) x = x
  rw [map_one]
  rfl

theorem orthogonalSphereAction_mul
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Matrix.orthogonalGroup ι ℝ) (x : UnitSphere (EuclideanSpace ℝ ι)) :
    orthogonalSphereAction U (orthogonalSphereAction V x) =
      orthogonalSphereAction (U * V) x := by
  change unitSphereMap (orthogonalLinearIsometryEquiv U)
      (unitSphereMap (orthogonalLinearIsometryEquiv V) x) =
    unitSphereMap (orthogonalLinearIsometryEquiv (U * V)) x
  rw [map_mul]
  rfl

/-- The orthogonal action on the unit sphere is jointly continuous. -/
theorem continuous_orthogonalSphereAction (n : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
      orthogonalSphereAction p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
    (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) p.1.1 p.2.1)
  rw [show (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
      UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
      (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) p.1.1 p.2.1) =
      fun p ↦ WithLp.toLp 2 (p.1.1.mulVec p.2.1.ofLp) by
    funext p
    rw [Matrix.toEuclideanCLM_toLp]]
  fun_prop

theorem measurable_orthogonalSphereAction (n : ℕ) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
        UnitSphere (EuclideanSpace ℝ (Fin n)) ↦
      orthogonalSphereAction p.1 p.2) :=
  (continuous_orthogonalSphereAction n).measurable

/-- The orthogonal-matrix action is transitive on every Euclidean unit sphere. -/
theorem orthogonalSphereAction_transitive
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x₀ x : UnitSphere (EuclideanSpace ℝ ι)) :
    ∃ U : Matrix.orthogonalGroup ι ℝ, x = orthogonalSphereAction U x₀ := by
  rcases exists_linearIsometryEquiv_apply_eq x₀ x with ⟨f, hf⟩
  refine ⟨orthogonalLinearIsometryEquiv.symm f, ?_⟩
  apply Subtype.ext
  change (x : EuclideanSpace ℝ ι) =
    orthogonalLinearIsometryEquiv (orthogonalLinearIsometryEquiv.symm f) x₀
  rw [orthogonalLinearIsometryEquiv.apply_symm_apply]
  exact hf.symm

end OrthogonalAction

section OrthogonalHaarOnSphere

/-- Invariance of a sphere probability measure under every orthogonal matrix. -/
def IsOrthogonallyInvariant {n : ℕ}
    (μ : ProbabilityMeasure (UnitSphere (EuclideanSpace ℝ (Fin n)))) : Prop :=
  ∀ U : Matrix.orthogonalGroup (Fin n) ℝ,
    μ.map (measurable_unitSphereMap (orthogonalLinearIsometryEquiv U)).aemeasurable = μ

/-- Uniqueness of an orthogonally invariant probability measure on the Euclidean
unit sphere. -/
theorem probabilityMeasure_eq_orthogonalHaarOrbit
    {n : ℕ} (x₀ : UnitSphere (EuclideanSpace ℝ (Fin n)))
    (μ : ProbabilityMeasure (UnitSphere (EuclideanSpace ℝ (Fin n))))
    (hinv : IsOrthogonallyInvariant μ) :
    μ = haarOrbitProbability orthogonalSphereAction
      (measurable_orthogonalSphereAction n) x₀ := by
  apply probabilityMeasure_eq_haarOrbit_of_invariant
      orthogonalSphereAction (measurable_orthogonalSphereAction n)
      orthogonalSphereAction_mul x₀
      (orthogonalSphereAction_transitive x₀) μ
  intro U
  have h := congrArg ProbabilityMeasure.toMeasure (hinv U)
  change Measure.map (unitSphereMap (orthogonalLinearIsometryEquiv U))
    (μ : Measure (UnitSphere (EuclideanSpace ℝ (Fin n)))) = μ
  simpa only [ProbabilityMeasure.toMeasure_map] using h

/-- The normalized-Gaussian direction law is orthogonally invariant. -/
theorem isOrthogonallyInvariant_gaussianSphereProbability
    {n : ℕ} (hn : 0 < n) :
    IsOrthogonallyInvariant (gaussianSphereProbability n hn) := by
  intro U
  exact gaussianSphereProbability_map_unitSphereMap hn
    (orthogonalLinearIsometryEquiv U)

/-- The Haar orbit of any unit vector is the normalized-standard-Gaussian direction
law.  This is the uniqueness bridge between Haar columns and Gaussian directions. -/
theorem orthogonalHaarOrbit_eq_gaussianSphereProbability
    {n : ℕ} (hn : 0 < n)
    (x₀ : UnitSphere (EuclideanSpace ℝ (Fin n))) :
    haarOrbitProbability orthogonalSphereAction
        (measurable_orthogonalSphereAction n) x₀ =
      gaussianSphereProbability n hn := by
  exact (probabilityMeasure_eq_orthogonalHaarOrbit x₀
    (gaussianSphereProbability n hn)
    (isOrthogonallyInvariant_gaussianSphereProbability hn)).symm

/-- The `i`th column of an orthogonal matrix, bundled as a point of the unit sphere. -/
noncomputable def orthogonalColumnOnSphere {n : ℕ} (i : Fin n)
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    UnitSphere (EuclideanSpace ℝ (Fin n)) :=
  orthogonalSphereAction U (coordinateUnitSpherePoint i)

/-- The bundled column really has the entries of the corresponding matrix column. -/
@[simp]
theorem orthogonalColumnOnSphere_coe {n : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (i : Fin n) :
    (orthogonalColumnOnSphere i U : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun j ↦ U.1 j i) := by
  rw [orthogonalColumnOnSphere, orthogonalSphereAction, unitSphereMap_coe,
    orthogonalLinearIsometryEquiv_apply]
  change (Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) U.1
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
    WithLp.toLp 2 (fun j ↦ U.1 j i)
  rw [EuclideanSpace.basisFun_apply, Matrix.toEuclideanCLM_toLp,
    PiLp.ofLp_single, Matrix.mulVec_single_one]
  rfl

theorem measurable_orthogonalColumnOnSphere {n : ℕ} (i : Fin n) :
    Measurable (orthogonalColumnOnSphere i) :=
  measurable_haarOrbit orthogonalSphereAction
    (measurable_orthogonalSphereAction n) (coordinateUnitSpherePoint i)

/-- The law of one fixed column of a Haar-distributed orthogonal matrix. -/
noncomputable def orthogonalHaarColumnProbability {n : ℕ} (i : Fin n) :
    ProbabilityMeasure (UnitSphere (EuclideanSpace ℝ (Fin n))) :=
  (haarProbability (Matrix.orthogonalGroup (Fin n) ℝ)).map
    (measurable_orthogonalColumnOnSphere i).aemeasurable

@[simp]
theorem orthogonalHaarColumnProbability_toMeasure {n : ℕ} (i : Fin n) :
    (orthogonalHaarColumnProbability i :
        Measure (UnitSphere (EuclideanSpace ℝ (Fin n)))) =
      Measure.map (orthogonalColumnOnSphere i)
        (haarProbability (Matrix.orthogonalGroup (Fin n) ℝ) :
          Measure (Matrix.orthogonalGroup (Fin n) ℝ)) :=
  rfl

/-- **Haar-column/Gaussian-direction identification.**  The pushforward of Haar
probability on `O(n)` by any fixed column is the normalized-standard-Gaussian
direction law on the unit sphere. -/
theorem orthogonalHaarColumnProbability_eq_gaussianSphereProbability
    {n : ℕ} (hn : 0 < n) (i : Fin n) :
    orthogonalHaarColumnProbability i = gaussianSphereProbability n hn := by
  change haarOrbitProbability orthogonalSphereAction
      (measurable_orthogonalSphereAction n) (coordinateUnitSpherePoint i) = _
  exact orthogonalHaarOrbit_eq_gaussianSphereProbability hn _

end OrthogonalHaarOnSphere

end RotationMixing

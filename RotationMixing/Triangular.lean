import Mathlib

/-!
# Measure-preserving triangular shifts

The paper uses a triangular change of angle coordinates: coordinate `i` is translated by a
function of coordinates strictly before `i`.  The determinant argument from calculus is not
needed for measure preservation.  Conditionally on the preceding coordinates, Haar measure in
the current coordinate is translation invariant.

We formalize this observation for finite products of an arbitrary measurable additive group and
an arbitrary right-invariant measure.  In particular it applies to Haar probability on an
additive compact group, including additive circles.  Smoothness is stronger than the measurability
assumption used here.
-/

open MeasureTheory

namespace RotationMixing

universe u v

section Skew

variable {X : Type u} {G : Type v} [MeasurableSpace X] [MeasurableSpace G]
  [Add G] [MeasurableAdd₂ G]
  {μ : Measure X} {ν : Measure G}

/-- A measure-preserving map in the first coordinate, followed by a measurable
prefix-dependent right translation in the second coordinate, preserves the product measure. -/
theorem measurePreserving_skew_add_right [SFinite μ] [SFinite ν]
    [Measure.IsAddRightInvariant ν] {T : X → X} (hT : MeasurePreserving T μ μ)
    {a : X → G} (ha : Measurable a) :
    MeasurePreserving (fun z : X × G ↦ (T z.1, z.2 + a z.1)) (μ.prod ν) (μ.prod ν) := by
  refine hT.skew_product (μc := ν) (μd := ν) (g := fun x y ↦ y + a x) ?_ ?_
  · exact measurable_snd.add (ha.comp measurable_fst)
  · exact Filter.Eventually.of_forall fun x ↦
      Measure.IsAddRightInvariant.map_add_right_eq_self (μ := ν) (a x)

end Skew

section SplitLast

variable (G : Type u) [MeasurableSpace G]

/-- Measurable equivalence that splits a finite tuple into its initial segment and final entry. -/
def finSnocEquiv (n : ℕ) :
    (Fin (n + 1) → G) ≃ᵐ (Fin n → G) × G :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ G) (Fin.last n)).trans
    MeasurableEquiv.prodComm

variable {G}

/-- Splitting off the last coordinate identifies the finite product measure with the product of
the shorter tuple measure and the last-coordinate measure. -/
theorem measurePreserving_finSnocEquiv (ν : Measure G) [SigmaFinite ν] (n : ℕ) :
    MeasurePreserving (finSnocEquiv G n) (Measure.pi fun _ : Fin (n + 1) ↦ ν)
      ((Measure.pi fun _ : Fin n ↦ ν).prod ν) := by
  have h :=
    (MeasureTheory.Measure.measurePreserving_swap
      (μ := ν) (ν := Measure.pi fun _ : Fin n ↦ ν)).comp
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ν) (Fin.last n))
  have hfun :
      (finSnocEquiv G n : (Fin (n + 1) → G) → (Fin n → G) × G) =
        Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (n + 1) ↦ G) (Fin.last n)) := by
    rfl
  rw [hfun]
  simpa using h

end SplitLast

section TriangularMap

variable (G : Type u) [MeasurableSpace G] [AddGroup G]

/-- A recursively bundled triangular translation of `Fin n → G`.

At a successor step, `previous` transforms the initial `n` coordinates and the last coordinate
is translated on the right by `shift`, evaluated on the *original* initial coordinates. -/
inductive TriangularMap : ℕ → Type (u + 1)
  | nil : TriangularMap 0
  | snoc {n : ℕ} (previous : TriangularMap n) (shift : (Fin n → G) → G)
      (measurable_shift : Measurable shift) : TriangularMap (n + 1)

namespace TriangularMap

variable {G}

/-- The triangular map as an equivalence.  Its inverse recursively recovers the preceding
coordinates before undoing the translation of the current coordinate. -/
def toEquiv : {n : ℕ} → TriangularMap G n → (Fin n → G) ≃ (Fin n → G)
  | _, .nil => Equiv.refl _
  | n + 1, .snoc previous shift _ =>
      let e := (finSnocEquiv G n).toEquiv
      (e.trans ((toEquiv previous).prodShear fun x ↦ Equiv.addRight (shift x))).trans e.symm

instance {n : ℕ} : CoeFun (TriangularMap G n) fun _ ↦ (Fin n → G) → (Fin n → G) where
  coe T := T.toEquiv

theorem bijective {n : ℕ} (T : TriangularMap G n) : Function.Bijective T :=
  T.toEquiv.bijective

@[simp] theorem nil_apply (x : Fin 0 → G) : (TriangularMap.nil : TriangularMap G 0) x = x :=
  rfl

/-- Under the prefix/last-coordinate decomposition, a successor triangular map transforms the
prefix recursively and translates the last coordinate by the prescribed function of the original
prefix. -/
@[simp] theorem finSnocEquiv_apply_snoc {n : ℕ} (previous : TriangularMap G n)
    (shift : (Fin n → G) → G) (hshift : Measurable shift) (x : Fin (n + 1) → G) :
    finSnocEquiv G n (TriangularMap.snoc previous shift hshift x) =
      (previous (finSnocEquiv G n x).1,
        (finSnocEquiv G n x).2 + shift (finSnocEquiv G n x).1) := by
  simp [TriangularMap.toEquiv]

variable [MeasurableAdd₂ G]

/-- Every bundled triangular shift preserves every finite product of a right-invariant measure. -/
theorem measurePreserving {n : ℕ} (T : TriangularMap G n) (ν : Measure G) [SigmaFinite ν]
    [Measure.IsAddRightInvariant ν] :
    MeasurePreserving T (Measure.pi fun _ : Fin n ↦ ν) (Measure.pi fun _ : Fin n ↦ ν) := by
  induction T with
  | nil =>
      simpa [TriangularMap.toEquiv] using
        (MeasurePreserving.id (Measure.pi fun _ : Fin 0 ↦ ν))
  | @snoc n previous shift hshift ih =>
      let e := finSnocEquiv G n
      have he :
          MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) ↦ ν)
            ((Measure.pi fun _ : Fin n ↦ ν).prod ν) :=
        measurePreserving_finSnocEquiv ν n
      have hs :
          MeasurePreserving
            (fun z : (Fin n → G) × G ↦ (previous z.1, z.2 + shift z.1))
            ((Measure.pi fun _ : Fin n ↦ ν).prod ν)
            ((Measure.pi fun _ : Fin n ↦ ν).prod ν) :=
        measurePreserving_skew_add_right ih hshift
      have he' :
          MeasurePreserving e.symm ((Measure.pi fun _ : Fin n ↦ ν).prod ν)
            (Measure.pi fun _ : Fin (n + 1) ↦ ν) :=
        he.symm e
      simpa [TriangularMap.toEquiv, e, Function.comp_def] using he'.comp (hs.comp he)

/-- For a right-invariant probability measure, a triangular shift sends an independent product
sample to a sample with exactly the same independent product law. -/
theorem map_pi_eq_self {n : ℕ} (T : TriangularMap G n) (ν : ProbabilityMeasure G)
    [Measure.IsAddRightInvariant (ν : Measure G)] :
    Measure.map T (Measure.pi fun _ : Fin n ↦ (ν : Measure G)) =
      Measure.pi fun _ : Fin n ↦ (ν : Measure G) :=
  (T.measurePreserving (ν : Measure G)).map_eq

end TriangularMap

end TriangularMap

section HaarProbability

variable {H : Type u} [MeasurableSpace H] [TopologicalSpace H] [AddCommGroup H]
  [MeasurableAdd₂ H]

/-- Specialization to Haar probability on an additive commutative group.  Compactness is one
standard source of such a probability measure, but is not needed once the measure is supplied. -/
theorem TriangularMap.measurePreserving_addHaarProbability {n : ℕ} (T : TriangularMap H n)
    (ν : ProbabilityMeasure H) [Measure.IsAddHaarMeasure (ν : Measure H)] :
    MeasurePreserving T (Measure.pi fun _ : Fin n ↦ (ν : Measure H))
      (Measure.pi fun _ : Fin n ↦ (ν : Measure H)) :=
  T.measurePreserving (ν : Measure H)

end HaarProbability

section AddCircle

variable {period : ℝ} [Fact (0 < period)]

/-- A triangular shift of finitely many circle coordinates preserves the independent normalized
Haar law.  This is the direct additive-circle version of the paper's triangular angle lemma. -/
theorem TriangularMap.measurePreserving_haarAddCircle {n : ℕ}
    (T : TriangularMap (AddCircle period) n) :
    MeasurePreserving T
      (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle)
      (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) :=
  T.measurePreserving AddCircle.haarAddCircle

/-- The pushforward formulation: after a triangular circle shift, the coordinates still have
exactly the independent normalized Haar distribution. -/
theorem TriangularMap.map_pi_haarAddCircle_eq_self {n : ℕ}
    (T : TriangularMap (AddCircle period) n) :
    Measure.map T (Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle) =
      Measure.pi fun _ : Fin n ↦ AddCircle.haarAddCircle :=
  T.measurePreserving_haarAddCircle.map_eq

end AddCircle

end RotationMixing

import RotationMixing.OrderedTreeSweep
import RotationMixing.MainUpperUnconditional

/-!
# Component kernels and upper-bound interface for ordered-tree sweeps

This module constructs the exact fixed-parity determinant-component kernels
for an arbitrary ordered rooted tree.  It proves continuity, Haar stationarity,
fair-parity reconstruction of the manuscript's tree-sweep law, and exposes the
single analytic contraction statement needed by the generic globalization
machinery.
-/

open Filter Matrix MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology ProbabilityTheory

namespace RotationMixing

noncomputable section

/-- A tree sweep with a prescribed-parity permutation, parametrized by a
uniform even permutation. -/
def rawOrderedTreeComponentSweepFactor
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (omega : ComponentSweepRandomness d) : OrthogonalMatrix (d + 1) :=
  orderedTreeSweep d T omega.1 *
    permutationOrthogonal (d + 1)
      (componentParityPermutation d hd odd omega.2)

@[simp]
theorem rawOrderedTreeComponentSweepFactor_det
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    Matrix.det (rawOrderedTreeComponentSweepFactor d hd T odd omega).1 =
      if odd then -1 else 1 := by
  change Matrix.det ((orderedTreeSweep d T omega.1).1 *
      (permutationOrthogonal (d + 1)
        (componentParityPermutation d hd odd omega.2)).1) = _
  rw [Matrix.det_mul, orderedTreeSweep_det,
    permutationOrthogonal_det, one_mul, componentParityPermutation_sign]
  cases odd <;> norm_num

theorem measurable_rawOrderedTreeComponentSweepFactor
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Measurable (rawOrderedTreeComponentSweepFactor d hd T odd) := by
  exact ((measurable_orderedTreeSweep d T).comp measurable_fst).mul
    ((measurable_permutationOrthogonal (d + 1)).comp
      ((measurable_componentParityPermutation d hd odd).comp measurable_snd))

theorem continuous_rawOrderedTreeComponentSweepFactor
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Continuous (rawOrderedTreeComponentSweepFactor d hd T odd) := by
  exact ((continuous_orderedTreeSweep d T).comp continuous_fst).mul
    ((continuous_permutationOrthogonal (d + 1)).comp
      ((continuous_componentParityPermutation d hd odd).comp continuous_snd))

/-- The prescribed-parity raw tree factor law. -/
def rawOrderedTreeComponentSweepFactorLaw
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (componentSweepParameterLaw d).map
    (measurable_rawOrderedTreeComponentSweepFactor d hd T odd).aemeasurable

theorem rawOrderedTreeComponentSweepFactorLaw_fair_mixture
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (rawOrderedTreeComponentSweepFactorLaw d hd T) =
      orderedTreeSweepLaw d T := by
  have hterm : rawOrderedTreeComponentSweepFactorLaw d hd T =
      fun odd ↦ (componentParitySweepParameterLaw d hd odd).map
        (measurable_orderedTreeSweepFactor d T).aemeasurable := by
    funext odd
    apply ProbabilityMeasure.toMeasure_injective
    simp only [rawOrderedTreeComponentSweepFactorLaw,
      ProbabilityMeasure.toMeasure_map]
    rw [← componentSweepParameterLaw_map_toSweepRandomness d hd odd]
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_orderedTreeSweepFactor d T)
      (measurable_componentSweepRandomnessToSweepRandomness d hd odd)]
    rfl
  rw [hterm]
  unfold orderedTreeSweepLaw
  rw [← probabilityMixture_map ParityCouplingKernel.fairWeight
    ParityCouplingKernel.fairWeight_sum
    (componentParitySweepParameterLaw d hd)
    (measurable_orderedTreeSweepFactor d T)]
  rw [componentParitySweepParameterLaw_fair_mixture]

/-- A prescribed-parity tree sweep transported to the determinant-one
component by the canonical right reflection. -/
def correctedOrderedTreeComponentSweepStep
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (p : OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) 1 :=
  ⟨(rawOrderedTreeComponentSweepFactor d hd T odd p.2 * p.1.1) *
      componentParityReflection d hd odd, by
    change Matrix.det
      (((rawOrderedTreeComponentSweepFactor d hd T odd p.2).1 * p.1.1.1) *
        (componentParityReflection d hd odd).1) = 1
    rw [Matrix.det_mul, Matrix.det_mul,
      rawOrderedTreeComponentSweepFactor_det, p.1.2,
      componentParityReflection_det]
    cases odd <;> norm_num [componentParitySign]⟩

@[simp]
theorem correctedOrderedTreeComponentSweepStep_val
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (p : OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) :
    (correctedOrderedTreeComponentSweepStep d hd T odd p).1 =
      (rawOrderedTreeComponentSweepFactor d hd T odd p.2 * p.1.1) *
        componentParityReflection d hd odd := rfl

theorem continuous_correctedOrderedTreeComponentSweepStep
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Continuous (correctedOrderedTreeComponentSweepStep d hd T odd) := by
  apply (orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous_iff.mpr
  exact (((continuous_rawOrderedTreeComponentSweepFactor d hd T odd).comp
    continuous_snd).mul
      ((orthogonalDetComponent_val_isEmbedding (d + 1) 1).continuous.comp
        continuous_fst)).mul continuous_const

theorem measurable_correctedOrderedTreeComponentSweepStep
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Measurable (correctedOrderedTreeComponentSweepStep d hd T odd) :=
  (continuous_correctedOrderedTreeComponentSweepStep d hd T odd).measurable

/-- Corrected tree-sweep Markov kernel on the determinant-one component. -/
noncomputable def correctedOrderedTreeComponentSweepKernel
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Kernel (OrthogonalDetComponent (d + 1) 1)
      (OrthogonalDetComponent (d + 1) 1) :=
  (Kernel.id ×ₖ
      Kernel.const (OrthogonalDetComponent (d + 1) 1)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))).map
    (correctedOrderedTreeComponentSweepStep d hd T odd)

noncomputable instance correctedOrderedTreeComponentSweepKernel_isMarkov
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    IsMarkovKernel (correctedOrderedTreeComponentSweepKernel d hd T odd) := by
  unfold correctedOrderedTreeComponentSweepKernel
  exact Kernel.IsMarkovKernel.map _
    (measurable_correctedOrderedTreeComponentSweepStep d hd T odd)

def correctedOrderedTreeComponentSweepAt
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1)
    (omega : ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) 1 :=
  correctedOrderedTreeComponentSweepStep d hd T odd (x, omega)

theorem measurable_correctedOrderedTreeComponentSweepAt
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1) :
    Measurable (correctedOrderedTreeComponentSweepAt d hd T odd x) :=
  (measurable_correctedOrderedTreeComponentSweepStep d hd T odd).comp
    (measurable_const.prodMk measurable_id)

theorem continuous_correctedOrderedTreeComponentSweepAt
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1) :
    Continuous (correctedOrderedTreeComponentSweepAt d hd T odd x) :=
  (continuous_correctedOrderedTreeComponentSweepStep d hd T odd).comp
    (continuous_const.prodMk continuous_id)

@[simp]
theorem rawOrderedTreeComponentSweepFactor_det_mul_reflection_det
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    (rawOrderedTreeComponentSweepFactor d hd T odd omega).1.det *
      (componentParityReflection d hd odd).1.det = 1 := by
  rw [rawOrderedTreeComponentSweepFactor_det,
    componentParityReflection_det]
  cases odd <;> norm_num [componentParitySign]

theorem correctedOrderedTreeComponentSweepAt_eq_componentSandwich
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (omega : ComponentSweepRandomness d)
    (x : OrthogonalDetComponent (d + 1) 1) :
    correctedOrderedTreeComponentSweepAt d hd T odd x omega =
      componentSandwich
        (rawOrderedTreeComponentSweepFactor d hd T odd omega)
        (componentParityReflection d hd odd)
        (rawOrderedTreeComponentSweepFactor_det_mul_reflection_det
          d hd T odd omega) x := by
  apply Subtype.ext
  rfl

theorem measurePreserving_correctedOrderedTreeComponentSweepAt_haar
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (omega : ComponentSweepRandomness d) :
    MeasurePreserving
      (correctedOrderedTreeComponentSweepAt d hd T odd · omega)
      (haarProbability (OrthogonalDetComponent (d + 1) 1) :
        Measure (OrthogonalDetComponent (d + 1) 1))
      (haarProbability (OrthogonalDetComponent (d + 1) 1) :
        Measure (OrthogonalDetComponent (d + 1) 1)) := by
  have hmeas : Measurable
      (fun x ↦ correctedOrderedTreeComponentSweepAt d hd T odd x omega) :=
    (measurable_correctedOrderedTreeComponentSweepStep d hd T odd).comp
      (measurable_id.prodMk measurable_const)
  refine ⟨hmeas, ?_⟩
  have heq : (correctedOrderedTreeComponentSweepAt d hd T odd · omega) =
      componentSandwich
        (rawOrderedTreeComponentSweepFactor d hd T odd omega)
        (componentParityReflection d hd odd)
        (rawOrderedTreeComponentSweepFactor_det_mul_reflection_det
          d hd T odd omega) := by
    funext x
    exact correctedOrderedTreeComponentSweepAt_eq_componentSandwich
      d hd T odd omega x
  rw [heq]
  exact congrArg ProbabilityMeasure.toMeasure
    (componentHaar_map_sandwich
      (rawOrderedTreeComponentSweepFactor d hd T odd omega)
      (componentParityReflection d hd odd)
      (rawOrderedTreeComponentSweepFactor_det_mul_reflection_det
        d hd T odd omega))

def correctedOrderedTreeComponentSweepPointLaw
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1) :
    ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1) :=
  (componentSweepParameterLaw d).map
    (measurable_correctedOrderedTreeComponentSweepAt d hd T odd x).aemeasurable

/-- Pair corrected ordered-tree outputs from one base parameter and an
arbitrary transformed parameter. -/
def correctedOrderedTreeComponentCoupledOutput
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (omega : ComponentSweepRandomness d) :
    OrthogonalDetComponent (d + 1) 1 ×
      OrthogonalDetComponent (d + 1) 1 :=
  (correctedOrderedTreeComponentSweepAt d hd T odd x omega,
    correctedOrderedTreeComponentSweepAt d hd T odd y (transform omega))

theorem measurable_correctedOrderedTreeComponentCoupledOutput
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    {transform : ComponentSweepRandomness d → ComponentSweepRandomness d}
    (htransform : Measurable transform) :
    Measurable
      (correctedOrderedTreeComponentCoupledOutput
        d hd T odd x y transform) :=
  (measurable_correctedOrderedTreeComponentSweepAt d hd T odd x).prodMk
    ((measurable_correctedOrderedTreeComponentSweepAt d hd T odd y).comp
      htransform)

/-- Sharing the base randomness and applying any measure-preserving
parameter transform on the second side gives a coupling of the two corrected
ordered-tree point laws. -/
noncomputable def
    correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (htransform : MeasurePreserving transform
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) :
    Coupling (correctedOrderedTreeComponentSweepPointLaw d hd T odd x)
      (correctedOrderedTreeComponentSweepPointLaw d hd T odd y) where
  joint := (componentSweepParameterLaw d).map
    (measurable_correctedOrderedTreeComponentCoupledOutput
      d hd T odd x y htransform.measurable).aemeasurable
  map_fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst
      (measurable_correctedOrderedTreeComponentCoupledOutput
        d hd T odd x y htransform.measurable)]
    rfl
  map_snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd
      (measurable_correctedOrderedTreeComponentCoupledOutput
        d hd T odd x y htransform.measurable)]
    change Measure.map
        (correctedOrderedTreeComponentSweepAt d hd T odd y ∘ transform)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) =
      Measure.map (correctedOrderedTreeComponentSweepAt d hd T odd y)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
    rw [← Measure.map_map
      (measurable_correctedOrderedTreeComponentSweepAt d hd T odd y)
      htransform.measurable, htransform.map_eq]

/-- Exact quadratic cost of the transformed-randomness ordered-tree
coupling. -/
theorem
    correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving_pCost_two
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (htransform : MeasurePreserving transform
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) :
    (correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving
        d hd T odd x y transform htransform).pCost 2 =
      ∫⁻ omega, edist
          (correctedOrderedTreeComponentSweepAt d hd T odd x omega)
          (correctedOrderedTreeComponentSweepAt
            d hd T odd y (transform omega)) ^ 2
        ∂(componentSweepParameterLaw d : Measure
          (ComponentSweepRandomness d)) := by
  rw [Coupling.pCost]
  change (∫⁻ z, edist z.1 z.2 ^ 2 ∂Measure.map
      (correctedOrderedTreeComponentCoupledOutput
        d hd T odd x y transform)
      (componentSweepParameterLaw d : Measure
        (ComponentSweepRandomness d))) = _
  rw [lintegral_map (measurable_edist.pow_const 2)
    (measurable_correctedOrderedTreeComponentCoupledOutput
      d hd T odd x y htransform.measurable)]
  rfl

/-- `W₂` bound supplied directly by a measure-preserving transformed-
randomness coupling. -/
theorem
    correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_le_of_measurePreserving
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x y : OrthogonalDetComponent (d + 1) 1)
    (transform : ComponentSweepRandomness d → ComponentSweepRandomness d)
    (htransform : MeasurePreserving transform
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) :
    wasserstein 2
        (correctedOrderedTreeComponentSweepPointLaw d hd T odd x)
        (correctedOrderedTreeComponentSweepPointLaw d hd T odd y) ≤
      (∫⁻ omega, edist
          (correctedOrderedTreeComponentSweepAt d hd T odd x omega)
          (correctedOrderedTreeComponentSweepAt
            d hd T odd y (transform omega)) ^ 2
        ∂(componentSweepParameterLaw d : Measure
          (ComponentSweepRandomness d))) ^ ((2 : ℝ)⁻¹) := by
  have h := wasserstein_le_of_coupling 2 (by norm_num)
    (correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving
      d hd T odd x y transform htransform)
  rw [correctedOrderedTreeComponentSweepCouplingOfMeasurePreserving_pCost_two]
    at h
  convert h using 1 <;> norm_num

theorem correctedOrderedTreeComponentSweepKernel_apply
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1) :
    correctedOrderedTreeComponentSweepKernel d hd T odd x =
      correctedOrderedTreeComponentSweepPointLaw d hd T odd x := by
  rw [correctedOrderedTreeComponentSweepKernel, Kernel.map_apply _
    (measurable_correctedOrderedTreeComponentSweepStep d hd T odd),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod]
  rw [Measure.map_map
    (measurable_correctedOrderedTreeComponentSweepStep d hd T odd)
    measurable_prodMk_left]
  simp only [correctedOrderedTreeComponentSweepPointLaw, Function.comp_def,
    ProbabilityMeasure.toMeasure_map]
  congr 1

theorem markovKernelAction_correctedOrderedTreeComponentSweepKernel
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    markovKernelAction
        (correctedOrderedTreeComponentSweepKernel d hd T odd) mu =
      (mu.prod (componentSweepParameterLaw d)).map
        (measurable_correctedOrderedTreeComponentSweepStep
          d hd T odd).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change (correctedOrderedTreeComponentSweepKernel d hd T odd) ∘ₘ
      (mu : Measure (OrthogonalDetComponent (d + 1) 1)) = _
  rw [correctedOrderedTreeComponentSweepKernel]
  rw [← Measure.map_comp]
  rw [← Measure.compProd_eq_comp_prod, Measure.compProd_const]
  rfl
  exact measurable_correctedOrderedTreeComponentSweepStep d hd T odd

theorem correctedOrderedTreeComponentSweepKernel_preserves_componentHaar
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    markovKernelAction (correctedOrderedTreeComponentSweepKernel d hd T odd)
        (haarProbability (OrthogonalDetComponent (d + 1) 1)) =
      haarProbability (OrthogonalDetComponent (d + 1) 1) := by
  rw [markovKernelAction_correctedOrderedTreeComponentSweepKernel]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  let H : Measure (OrthogonalDetComponent (d + 1) 1) :=
    haarProbability (OrthogonalDetComponent (d + 1) 1)
  let P : Measure (ComponentSweepRandomness d) := componentSweepParameterLaw d
  let flippedOutput :
      ComponentSweepRandomness d × OrthogonalDetComponent (d + 1) 1 →
        OrthogonalDetComponent (d + 1) 1 := fun p ↦
    correctedOrderedTreeComponentSweepAt d hd T odd p.2 p.1
  have hflipped : Measurable flippedOutput := by
    exact (measurable_correctedOrderedTreeComponentSweepStep d hd T odd).comp
      (measurable_snd.prodMk measurable_fst)
  have hskew : MeasurePreserving
      (fun p : ComponentSweepRandomness d ×
          OrthogonalDetComponent (d + 1) 1 ↦ (p.1, flippedOutput p))
      (P.prod H) (P.prod H) := by
    refine (MeasurePreserving.id P).skew_product
      (g := fun omega x ↦
        correctedOrderedTreeComponentSweepAt d hd T odd x omega)
      hflipped ?_
    exact Filter.Eventually.of_forall fun omega ↦
      (measurePreserving_correctedOrderedTreeComponentSweepAt_haar
        d hd T odd omega).map_eq
  have hsnd : MeasurePreserving Prod.snd (P.prod H) H :=
    measurePreserving_snd
  have hout : MeasurePreserving flippedOutput (P.prod H) H := by
    have h := hsnd.comp hskew
    simpa [flippedOutput, Function.comp_def] using h
  have hswap : MeasurePreserving Prod.swap (H.prod P) (P.prod H) :=
    Measure.measurePreserving_swap
  have htotal := hout.comp hswap
  have hfun : correctedOrderedTreeComponentSweepStep d hd T odd =
      flippedOutput ∘ Prod.swap := by
    funext p
    rfl
  change Measure.map
    (correctedOrderedTreeComponentSweepStep d hd T odd) (H.prod P) = H
  rw [hfun]
  exact htotal.map_eq

@[simp]
theorem correctedOrderedTreeComponentSweepKernel_pointLaw
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (x : OrthogonalDetComponent (d + 1) 1) :
    LocalToGlobal.kernelPointLaw
        (correctedOrderedTreeComponentSweepKernel d hd T odd) x =
      correctedOrderedTreeComponentSweepPointLaw d hd T odd x := by
  apply ProbabilityMeasure.toMeasure_injective
  exact correctedOrderedTreeComponentSweepKernel_apply d hd T odd x

theorem continuous_correctedOrderedTreeComponentSweepPointLaw
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Continuous (correctedOrderedTreeComponentSweepPointLaw d hd T odd) := by
  let kappa := componentSweepParameterLaw d
  let joint : OrthogonalDetComponent (d + 1) 1 →
      ProbabilityMeasure
        (OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) :=
    fun x ↦ (MeasureTheory.diracProba x).prod kappa
  have hjoint : Continuous joint := by
    exact ProbabilityMeasure.continuous_prod.comp
      (MeasureTheory.continuous_diracProba.prodMk continuous_const)
  have hmap : Continuous
      (fun mu : ProbabilityMeasure
          (OrthogonalDetComponent (d + 1) 1 × ComponentSweepRandomness d) ↦
        mu.map
          (measurable_correctedOrderedTreeComponentSweepStep
            d hd T odd).aemeasurable) :=
    ProbabilityMeasure.continuous_map
      (continuous_correctedOrderedTreeComponentSweepStep d hd T odd)
  have hfull : Continuous (fun x ↦
      ((MeasureTheory.diracProba x).prod kappa).map
        (measurable_correctedOrderedTreeComponentSweepStep
          d hd T odd).aemeasurable) := hmap.comp hjoint
  have heq : correctedOrderedTreeComponentSweepPointLaw d hd T odd = fun x ↦
      ((MeasureTheory.diracProba x).prod kappa).map
        (measurable_correctedOrderedTreeComponentSweepStep
          d hd T odd).aemeasurable := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    simp only [correctedOrderedTreeComponentSweepPointLaw,
      ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    change Measure.map (correctedOrderedTreeComponentSweepAt d hd T odd x)
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)) =
      Measure.map (correctedOrderedTreeComponentSweepStep d hd T odd)
        ((Measure.dirac x).prod
          (kappa : Measure (ComponentSweepRandomness d)))
    rw [Measure.dirac_prod, Measure.map_map
      (measurable_correctedOrderedTreeComponentSweepStep d hd T odd)
      measurable_prodMk_left]
    congr 1
  rw [heq]
  exact hfull

theorem continuous_correctedOrderedTreeComponentSweepKernel_pointLaw
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool) :
    Continuous (LocalToGlobal.kernelPointLaw
      (correctedOrderedTreeComponentSweepKernel d hd T odd)) := by
  have heq : LocalToGlobal.kernelPointLaw
      (correctedOrderedTreeComponentSweepKernel d hd T odd) =
      correctedOrderedTreeComponentSweepPointLaw d hd T odd := by
    funext x
    exact correctedOrderedTreeComponentSweepKernel_pointLaw d hd T odd x
  rw [heq]
  exact continuous_correctedOrderedTreeComponentSweepPointLaw d hd T odd

/-- Tree corrected kernels packaged as a parity coupling kernel, using the
attained optimal coupling on the compact determinant component. -/
noncomputable def correctedOrderedTreeComponentParityCouplingKernel
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) :
    ParityCouplingKernel (OrthogonalDetComponent (d + 1) 1) where
  law odd := markovKernelAction
    (correctedOrderedTreeComponentSweepKernel d hd T odd)
  lift _ {_ _} _ := compactOptimalCoupling _ _

@[simp]
theorem correctedOrderedTreeComponentParityCouplingKernel_lift_pCost
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    {mu nu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)}
    (pi : Coupling mu nu) :
    ((correctedOrderedTreeComponentParityCouplingKernel d hd T).lift odd pi).pCost 2 =
      optimalCost 2
        (markovKernelAction
          (correctedOrderedTreeComponentSweepKernel d hd T odd) mu)
        (markovKernelAction
          (correctedOrderedTreeComponentSweepKernel d hd T odd) nu) :=
  compactOptimalCoupling_pCost _ _

/-! ## Exact ambient realization -/

theorem componentParityDecode_correctedOrderedTreeComponentSweepAt
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (odd sigma : Bool) (z : OrthogonalDetComponent (d + 1) 1)
    (omega : ComponentSweepRandomness d) :
    componentParityDecodeRealization d hd (xor odd sigma)
        (correctedOrderedTreeComponentSweepAt d hd T odd z omega) =
      rawOrderedTreeComponentSweepFactor d hd T odd omega *
        componentParityDecodeRealization d hd sigma z := by
  apply Subtype.ext
  change
    (((rawOrderedTreeComponentSweepFactor d hd T odd omega).1 * z.1.1) *
        (componentParityReflection d hd odd).1) *
      (componentParityReflection d hd (xor odd sigma)).1 =
    (rawOrderedTreeComponentSweepFactor d hd T odd omega).1 *
      (z.1.1 * (componentParityReflection d hd sigma).1)
  have hreflect := congrArg Subtype.val
    (componentParityReflection_mul_xor d hd odd sigma)
  change (componentParityReflection d hd odd).1 *
      (componentParityReflection d hd (xor odd sigma)).1 =
        (componentParityReflection d hd sigma).1 at hreflect
  simp only [Matrix.mul_assoc]
  rw [hreflect]

theorem markovKernelAction_correctedOrderedTreeSweepKernel_map_decode
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (odd sigma : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    (markovKernelAction
        (correctedOrderedTreeComponentSweepKernel d hd T odd) mu).map
        (measurable_componentParityDecodeRealization
          d hd (xor odd sigma)).aemeasurable =
      samplerRandomLeftLaw
        (rawOrderedTreeComponentSweepFactorLaw d hd T odd)
        (decodedComponentLaw d hd sigma mu) := by
  rw [markovKernelAction_correctedOrderedTreeComponentSweepKernel]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [samplerRandomLeftLaw, decodedComponentLaw,
    rawOrderedTreeComponentSweepFactorLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map
    (measurable_componentParityDecodeRealization d hd (xor odd sigma))
    (measurable_correctedOrderedTreeComponentSweepStep d hd T odd)]
  rw [Measure.map_prod_map _ _
    (measurable_rawOrderedTreeComponentSweepFactor d hd T odd)
    (measurable_componentParityDecodeRealization d hd sigma)]
  rw [Measure.map_map measurable_mul
    ((measurable_rawOrderedTreeComponentSweepFactor d hd T odd).prodMap
      (measurable_componentParityDecodeRealization d hd sigma))]
  have hswap : Measure.map Prod.swap
      ((mu : Measure (OrthogonalDetComponent (d + 1) 1)).prod
        (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d))) =
      (componentSweepParameterLaw d : Measure (ComponentSweepRandomness d)).prod
        (mu : Measure (OrthogonalDetComponent (d + 1) 1)) :=
    Measure.prod_swap
  rw [← hswap]
  rw [Measure.map_map
    (measurable_mul.comp
      ((measurable_rawOrderedTreeComponentSweepFactor d hd T odd).prodMap
        (measurable_componentParityDecodeRealization d hd sigma)))
    measurable_swap]
  apply Measure.map_congr
  exact Filter.Eventually.of_forall fun p ↦ by
    simpa [Function.comp_def, correctedOrderedTreeComponentSweepAt] using
      componentParityDecode_correctedOrderedTreeComponentSweepAt
        d hd T odd sigma p.1 p.2

theorem decodedComponentLaw_fair_correctedOrderedTreeSweep
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d) (sigma : Bool)
    (mu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (fun omega ↦ decodedComponentLaw d hd omega
          (markovKernelAction
            (correctedOrderedTreeComponentSweepKernel d hd T (xor omega sigma))
            mu)) =
      samplerRandomLeftLaw (orderedTreeSweepLaw d T)
        (decodedComponentLaw d hd sigma mu) := by
  have hterm : (fun omega ↦ decodedComponentLaw d hd omega
      (markovKernelAction
        (correctedOrderedTreeComponentSweepKernel d hd T (xor omega sigma))
        mu)) =
      (fun omega ↦ samplerRandomLeftLaw
        (rawOrderedTreeComponentSweepFactorLaw d hd T (xor omega sigma))
        (decodedComponentLaw d hd sigma mu)) := by
    funext omega
    have hout : xor (xor omega sigma) sigma = omega := by
      cases omega <;> cases sigma <;> decide
    simpa only [decodedComponentLaw, hout] using
      (markovKernelAction_correctedOrderedTreeSweepKernel_map_decode
        d hd T (xor omega sigma) sigma mu)
  rw [hterm]
  rw [probabilityMixture_fair_xor sigma
    (fun odd ↦ samplerRandomLeftLaw
      (rawOrderedTreeComponentSweepFactorLaw d hd T odd)
      (decodedComponentLaw d hd sigma mu))]
  rw [samplerRandomLeftLaw_fair_mixture,
    rawOrderedTreeComponentSweepFactorLaw_fair_mixture]

/-- Output-label family after one fair corrected tree sweep. -/
def correctedOrderedTreeFullSweepLawFamily
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1))
    (omega : Bool) : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1) :=
  probabilityMixture weight hweight (fun sigma ↦
    markovKernelAction
      (correctedOrderedTreeComponentSweepKernel d hd T (xor omega sigma))
      (law sigma))

theorem decodedComponentMixture_correctedOrderedTreeFullSweepLawFamily
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (weight : Bool → ℝ≥0) (hweight : ∑ sigma, weight sigma = 1)
    (law : Bool → ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        (correctedOrderedTreeFullSweepLawFamily d hd T weight hweight law) =
      samplerRandomLeftLaw (orderedTreeSweepLaw d T)
        (decodedComponentMixture d hd weight hweight law) := by
  unfold decodedComponentMixture
  have hdecode (omega : Bool) :
      decodedComponentLaw d hd omega
          (correctedOrderedTreeFullSweepLawFamily
            d hd T weight hweight law omega) =
        probabilityMixture weight hweight (fun sigma ↦
          decodedComponentLaw d hd omega
            (markovKernelAction
              (correctedOrderedTreeComponentSweepKernel
                d hd T (xor omega sigma)) (law sigma))) := by
    unfold decodedComponentLaw correctedOrderedTreeFullSweepLawFamily
    exact probabilityMixture_map weight hweight _
      (measurable_componentParityDecodeRealization d hd omega)
  have houter :
      (fun omega ↦ decodedComponentLaw d hd omega
        (correctedOrderedTreeFullSweepLawFamily
          d hd T weight hweight law omega)) =
      (fun omega ↦ probabilityMixture weight hweight (fun sigma ↦
        decodedComponentLaw d hd omega
          (markovKernelAction
            (correctedOrderedTreeComponentSweepKernel
              d hd T (xor omega sigma)) (law sigma)))) := by
    funext omega
    exact hdecode omega
  rw [houter]
  rw [probabilityMixture_bool_comm
    ParityCouplingKernel.fairWeight weight
    ParityCouplingKernel.fairWeight_sum hweight]
  have hinner :
      (fun sigma ↦ probabilityMixture ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum (fun omega ↦
          decodedComponentLaw d hd omega
            (markovKernelAction
              (correctedOrderedTreeComponentSweepKernel
                d hd T (xor omega sigma)) (law sigma)))) =
      (fun sigma ↦ samplerRandomLeftLaw (orderedTreeSweepLaw d T)
        (decodedComponentLaw d hd sigma (law sigma))) := by
    funext sigma
    exact decodedComponentLaw_fair_correctedOrderedTreeSweep
      d hd T sigma (law sigma)
  rw [hinner]
  exact probabilityMixture_samplerRandomLeftLaw weight hweight
    (orderedTreeSweepLaw d T)
    (fun sigma ↦ decodedComponentLaw d hd sigma (law sigma))

theorem decodedComponentMixture_orderedTreeFullSweepPair_left
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        ((correctedOrderedTreeComponentParityCouplingKernel d hd T).fullSweepPair L).left =
      samplerRandomLeftLaw (orderedTreeSweepLaw d T)
        (decodedComponentMixture d hd L.weight L.weight_sum L.left) := by
  change decodedComponentMixture d hd ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum
      (correctedOrderedTreeFullSweepLawFamily
        d hd T L.weight L.weight_sum L.left) = _
  exact decodedComponentMixture_correctedOrderedTreeFullSweepLawFamily
    d hd T L.weight L.weight_sum L.left

theorem decodedComponentMixture_orderedTreeFullSweepPair_right
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    decodedComponentMixture d hd ParityCouplingKernel.fairWeight
        ParityCouplingKernel.fairWeight_sum
        ((correctedOrderedTreeComponentParityCouplingKernel d hd T).fullSweepPair L).right =
      samplerRandomLeftLaw (orderedTreeSweepLaw d T)
        (decodedComponentMixture d hd L.weight L.weight_sum L.right) := by
  change decodedComponentMixture d hd ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum
      (correctedOrderedTreeFullSweepLawFamily
        d hd T L.weight L.weight_sum L.right) = _
  exact decodedComponentMixture_correctedOrderedTreeFullSweepLawFamily
    d hd T L.weight L.weight_sum L.right

/-- The exact remaining analytic assertion for the ordered-tree upper bound.
All objects in this proposition are concrete mathlib probability kernels. -/
def OrderedTreeSharpComponentContraction (d : ℕ) (hd : 1 ≤ d)
    (T : OrderedRootedTree d) : Prop :=
  (correctedOrderedTreeComponentParityCouplingKernel d hd T).Contracts
    (contractionRateNNReal (d + 1))

/-! ## Generic globalization of a local tree point-law estimate -/

/-- Sum a uniform local skew-exponential edge estimate along a finite
exponential execution.  This step is independent of the analytic form of the
tree sweep. -/
theorem correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_execution_le
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hlocal : ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
      wasserstein 2
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd (skewExpDetComponent B * U)) ≤
        ENNReal.ofReal
          ((contractionRate (d + 1) + ε) * hsNorm B.1)) :
    ∀ (exec : List (SkewMatrix (d + 1)))
      (U : OrthogonalDetComponent (d + 1) 1),
      (∀ B ∈ exec, hsNorm B.1 < δ) →
      wasserstein 2
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd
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
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd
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
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd U)
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd
                (skewExpProductDetComponent rest.reverse * U')) ≤
          wasserstein 2
              (correctedOrderedTreeComponentSweepPointLaw
                d (by omega) T odd U)
              (correctedOrderedTreeComponentSweepPointLaw
                d (by omega) T odd U') +
            wasserstein 2
              (correctedOrderedTreeComponentSweepPointLaw
                d (by omega) T odd U')
              (correctedOrderedTreeComponentSweepPointLaw
                d (by omega) T odd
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

/-- Subdivision of exponential chains globalizes a uniform local tree
point-law estimate, with an arbitrary positive excess over the target
contraction rate. -/
theorem correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_global_le_add_of_local
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (hlocal : ∀ ε > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
        wasserstein 2
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd U)
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd (skewExpDetComponent B * U)) ≤
          ENNReal.ofReal
            ((contractionRate (d + 1) + ε) * hsNorm B.1))
    (ε : ℝ) (hε : 0 < ε)
    (U V : OrthogonalDetComponent (d + 1) 1) :
    wasserstein 2
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd U)
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd V) ≤
      ENNReal.ofReal (contractionRate (d + 1) + ε) * edist U V := by
  obtain ⟨δ, hδ, hedge⟩ := hlocal ε hε
  have hc : 0 ≤ contractionRate (d + 1) + ε :=
    add_nonneg (contractionRate_nonneg _) hε.le
  have hchain (C : ExpChain U.1 V.1) :
      wasserstein 2
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd V) ≤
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
      correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_execution_le
        d hd T odd hε hδ hedge D.steps.reverse U hsteps
    have hend : skewExpProductDetComponent D.steps * U = V := by
      apply Subtype.ext
      change skewExpProduct D.steps * U.1 = V.1
      exact D.endpoint
    rw [List.reverse_reverse, hend] at hsum
    calc
      wasserstein 2
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd V) ≤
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
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd U)
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd V) ≤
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

/-- Remove the positive excess from the preceding global estimate. -/
theorem correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_global_of_local
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (hlocal : ∀ ε > 0, ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
        wasserstein 2
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd U)
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd (skewExpDetComponent B * U)) ≤
          ENNReal.ofReal
            ((contractionRate (d + 1) + ε) * hsNorm B.1))
    (U V : OrthogonalDetComponent (d + 1) 1) :
    wasserstein 2
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd U)
        (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd V) ≤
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
      (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd U)
      (correctedOrderedTreeComponentSweepPointLaw d (by omega) T odd V) ≤
      ENNReal.ofReal (contractionRate (d + 1)) * edist U V := by
    apply ge_of_tendsto hF
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact
      correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_global_le_add_of_local
        d hd T odd hlocal ε hε U V
  have hrate : ENNReal.ofReal (contractionRate (d + 1)) =
      (contractionRateNNReal (d + 1) : ENNReal) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (contractionRate_nonneg _)]
    rfl
  rw [hrate] at hlim
  exact hlim

/-- A pointwise sharp tree point-law estimate contracts the corresponding
Markov-kernel action on arbitrary input laws. -/
theorem correctedOrderedTreeComponentSweep_markovKernelAction_wassersteinTwo_le_of_pointwise
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d) (odd : Bool)
    (hpoint : ∀ U V : OrthogonalDetComponent (d + 1) 1,
      wasserstein 2
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd V) ≤
        (contractionRateNNReal (d + 1) : ENNReal) * edist U V)
    (mu nu : ProbabilityMeasure (OrthogonalDetComponent (d + 1) 1)) :
    wasserstein 2
        (markovKernelAction
          (correctedOrderedTreeComponentSweepKernel
            d (by omega) T odd) mu)
        (markovKernelAction
          (correctedOrderedTreeComponentSweepKernel
            d (by omega) T odd) nu) ≤
      (contractionRateNNReal (d + 1) : ENNReal) *
        wasserstein 2 mu nu := by
  apply wasserstein_markovKernelAction_le
    (correctedOrderedTreeComponentSweepKernel d (by omega) T odd)
    (continuous_correctedOrderedTreeComponentSweepKernel_pointLaw
      d (by omega) T odd)
    (contractionRateNNReal (d + 1))
  intro U V
  simpa only [correctedOrderedTreeComponentSweepKernel_pointLaw] using
    hpoint U V

/-- Pointwise global contraction of both parity point laws implies the
concrete parity-coupling-kernel property consumed by the process theorem. -/
theorem correctedOrderedTreeComponentParityCouplingKernel_contracts_of_pointwise
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d)
    (hpoint : ∀ (odd : Bool)
      (U V : OrthogonalDetComponent (d + 1) 1),
      wasserstein 2
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd U)
          (correctedOrderedTreeComponentSweepPointLaw
            d (by omega) T odd V) ≤
        (contractionRateNNReal (d + 1) : ENNReal) * edist U V) :
    OrderedTreeSharpComponentContraction d (by omega) T := by
  intro odd mu nu pi
  rw [correctedOrderedTreeComponentParityCouplingKernel_lift_pCost]
  have hw :=
    correctedOrderedTreeComponentSweep_markovKernelAction_wassersteinTwo_le_of_pointwise
      d hd T odd (hpoint odd) mu nu
  calc
    optimalCost 2
        (markovKernelAction
          (correctedOrderedTreeComponentSweepKernel d (by omega) T odd) mu)
        (markovKernelAction
          (correctedOrderedTreeComponentSweepKernel d (by omega) T odd) nu) =
      wasserstein 2
          (markovKernelAction
            (correctedOrderedTreeComponentSweepKernel d (by omega) T odd) mu)
          (markovKernelAction
            (correctedOrderedTreeComponentSweepKernel d (by omega) T odd) nu) ^ 2 :=
        (wasserstein_two_pow_two _ _).symm
    _ ≤ ((contractionRateNNReal (d + 1) : ENNReal) *
          wasserstein 2 mu nu) ^ 2 := pow_le_pow_left' hw 2
    _ = (contractionRateNNReal (d + 1) : ENNReal) ^ 2 *
        optimalCost 2 mu nu := by
      rw [mul_pow, wasserstein_two_pow_two]
    _ ≤ (contractionRateNNReal (d + 1) : ENNReal) ^ 2 * pi.pCost 2 :=
      mul_le_mul_of_nonneg_left (optimalCost_le_pCost 2 pi) bot_le

/-- Strongest structural reduction for the ordered-tree upper bound: it is
enough to prove a uniform local `W₂` estimate on small skew-exponential
edges, separately for the two corrected parity point laws. -/
theorem correctedOrderedTreeComponentParityCouplingKernel_contracts_of_local
    (d : ℕ) (hd : 2 ≤ d) (T : OrderedRootedTree d)
    (hlocal : ∀ (odd : Bool) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ (U : OrthogonalDetComponent (d + 1) 1)
        (B : SkewMatrix (d + 1)), hsNorm B.1 < δ →
        wasserstein 2
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd U)
            (correctedOrderedTreeComponentSweepPointLaw
              d (by omega) T odd (skewExpDetComponent B * U)) ≤
          ENNReal.ofReal
            ((contractionRate (d + 1) + ε) * hsNorm B.1)) :
    OrderedTreeSharpComponentContraction d (by omega) T := by
  apply correctedOrderedTreeComponentParityCouplingKernel_contracts_of_pointwise
    d hd T
  intro odd U V
  exact correctedOrderedTreeComponentSweepPointLaw_wassersteinTwo_global_of_local
    d hd T odd (hlocal odd) U V

end

end RotationMixing

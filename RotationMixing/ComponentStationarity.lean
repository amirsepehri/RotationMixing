import RotationMixing.ComponentInitialization

/-!
# Stationarity of the comparison component laws

The right conditionals of the matched comparison pair are all normalized Haar
on the determinant-one component.  Corrected fixed-parity sweeps and corrected
deterministic insertions preserve that law.  After one fair-parity sweep the
external Boolean weights are fair, so label-aware decoding gives full Haar on
the ambient orthogonal group.
-/

open MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace RotationMixing

noncomputable section

/-- A finite probability mixture of one constant law is that law. -/
theorem probabilityMixture_const
    {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (w : ι → ℝ≥0) (hw : ∑ i, w i = 1) (mu : ProbabilityMeasure α) :
    probabilityMixture w hw (fun _ ↦ mu) = mu := by
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  simp only [probabilityMixture_toMeasure, Measure.coe_finsetSum,
    Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul]
  have hw' : (∑ i, (w i : ℝ≥0∞)) = 1 := by exact_mod_cast hw
  rw [hw', one_mul]

/-- All right component conditionals equal one common law. -/
def MatchedComponentPair.HasConstantRight
    {α : Type*} [MeasurableSpace α]
    (L : MatchedComponentPair α) (mu : ProbabilityMeasure α) : Prop :=
  ∀ sigma, L.right sigma = mu

namespace MatchedComponentPair

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
  [BorelSpace α] [SecondCountableTopology α]

/-- A parity kernel preserving `mu` preserves constant right conditionals
through a fair sweep. -/
theorem hasConstantRight_fullSweepPair
    (K : ParityCouplingKernel α) (L : MatchedComponentPair α)
    (mu : ProbabilityMeasure α) (hL : L.HasConstantRight mu)
    (hK : ∀ parity, K.law parity mu = mu) :
    (K.fullSweepPair L).HasConstantRight mu := by
  intro omega
  change probabilityMixture L.weight L.weight_sum
      (fun sigma ↦ K.law (xor omega sigma) (L.right sigma)) = mu
  have hfun : (fun sigma ↦ K.law (xor omega sigma) (L.right sigma)) =
      fun _ ↦ mu := by
    funext sigma
    rw [hL sigma, hK]
  rw [hfun]
  exact probabilityMixture_const L.weight L.weight_sum mu

/-- A deterministic isometry preserving `mu`, followed by any parity
relabeling, preserves constant right conditionals. -/
theorem hasConstantRight_applyPairRelabel
    (F : DeterministicIsometry α) (parity : Bool)
    (L : MatchedComponentPair α) (mu : ProbabilityMeasure α)
    (hL : L.HasConstantRight mu)
    (hF : mu.map F.measurable.aemeasurable = mu) :
    (F.applyPairRelabel parity L).HasConstantRight mu := by
  intro sigma
  change (L.right (xor parity sigma)).map F.measurable.aemeasurable = mu
  rw [hL, hF]

/-- Constant right conditionals persist through every corrected sweep and
deterministic insertion in an inhomogeneous schedule. -/
theorem hasConstantRight_iterateSweepPairsRelabel
    (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) (parity : ℕ → Bool)
    (L : MatchedComponentPair α) (mu : ProbabilityMeasure α)
    (hL : L.HasConstantRight mu)
    (hK : ∀ t p, (K t).law p mu = mu)
    (hF : ∀ t, mu.map (F t).measurable.aemeasurable = mu)
    (m : ℕ) :
    (iterateSweepPairsRelabel K F parity m L).HasConstantRight mu := by
  induction m with
  | zero => exact hL
  | succ m ih =>
      exact hasConstantRight_applyPairRelabel (F m) (parity m)
        ((K m).fullSweepPair (iterateSweepPairsRelabel K F parity m L)) mu
        ((iterateSweepPairsRelabel K F parity m L).hasConstantRight_fullSweepPair
          (K m) mu ih (hK m))
        (hF m)

/-- Every positive-depth relabeled fair-sweep iteration has fair external
component weights. -/
theorem iterateSweepPairsRelabel_weight_succ
    (K : ℕ → ParityCouplingKernel α)
    (F : ℕ → DeterministicIsometry α) (parity : ℕ → Bool)
    (L : MatchedComponentPair α) (m : ℕ) :
    (iterateSweepPairsRelabel K F parity (m + 1) L).weight =
      ParityCouplingKernel.fairWeight := by
  funext sigma
  change ParityCouplingKernel.fairWeight (xor (parity m) sigma) =
    ParityCouplingKernel.fairWeight sigma
  rfl

/-- Fair weights and constant component Haar conditionals decode to the full
ambient Haar law. -/
theorem realizedRight_eq_orthogonalHaar_of_fair_constant
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1))
    (hweight : L.weight = ParityCouplingKernel.fairWeight)
    (hright : L.HasConstantRight
      (haarProbability (OrthogonalDetComponent (d + 1) 1))) :
    L.realizedRight (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      haarProbability (OrthogonalMatrix (d + 1)) := by
  rw [← orthogonalHaarFromComponents_eq_haar d hd]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [MatchedComponentPair.realizedRight,
    orthogonalHaarFromComponents, probabilityMixture_toMeasure]
  apply Finset.sum_congr rfl
  intro sigma _
  rw [show L.weight sigma = ParityCouplingKernel.fairWeight sigma from
    congrFun hweight sigma]
  have hmap : (L.right sigma).map
        (measurable_componentParityDecodeRealization d hd sigma).aemeasurable =
      decodedComponentHaar d hd sigma := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (componentParityDecodeRealization d hd sigma)
        (L.right sigma : Measure (OrthogonalDetComponent (d + 1) 1)) =
      Measure.map (componentParityDecodeRealization d hd sigma)
        (haarProbability (OrthogonalDetComponent (d + 1) 1) :
          Measure (OrthogonalDetComponent (d + 1) 1))
    rw [hright sigma]
  exact congrArg (fun mu : Measure (OrthogonalMatrix (d + 1)) ↦
    (ParityCouplingKernel.fairWeight sigma : ℝ≥0∞) • mu)
      (congrArg ProbabilityMeasure.toMeasure hmap)

end MatchedComponentPair

/-- The concrete corrected parity kernel preserves component Haar for both
parities. -/
theorem correctedComponentParityCouplingKernel_preserves_componentHaar
    (d : ℕ) (hd : 1 ≤ d) (parity : Bool) :
    (correctedComponentParityCouplingKernel d hd).law parity
        (haarProbability (OrthogonalDetComponent (d + 1) 1)) =
      haarProbability (OrthogonalDetComponent (d + 1) 1) := by
  exact correctedComponentSweepKernel_preserves_componentHaar d hd parity

/-- Every corrected deterministic insertion preserves component Haar. -/
theorem correctedOrthogonalDeterministicIsometry_preserves_componentHaar
    (d : ℕ) (hd : 1 ≤ d) (A : OrthogonalMatrix (d + 1)) :
    (haarProbability (OrthogonalDetComponent (d + 1) 1)).map
        (correctedOrthogonalDeterministicIsometry d hd A).measurable.aemeasurable =
      haarProbability (OrthogonalDetComponent (d + 1) 1) := by
  exact correctedOrthogonalFactor_preserves_componentHaar d hd A

end

end RotationMixing

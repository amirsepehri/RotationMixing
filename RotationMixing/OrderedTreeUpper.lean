import RotationMixing.OrderedTreeContraction

/-!
# Global upper bound for a varying ordered-tree schedule

The component iteration in this file realizes exactly the concrete
`orderedTreeProcessLaw`.  All measure-theoretic, determinant, stationarity,
diameter, and metric-comparison steps are discharged.  The only remaining
input to the final rate theorem is the concrete sharp contraction property of
each one-tree kernel.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace RotationMixing

noncomputable section

/-- The tree queried at natural time `t`; values outside the schedule are
irrelevant to an iteration of depth `m`. -/
def orderedTreeAt (d m : ℕ) (T : Fin m → OrderedRootedTree d) (t : ℕ) :
    OrderedRootedTree d :=
  if ht : t < m then T ⟨t, ht⟩ else pathOrderedRootedTree d

theorem orderedTreeAt_eq (d m : ℕ) (T : Fin m → OrderedRootedTree d)
    {t : ℕ} (ht : t < m) : orderedTreeAt d m T t = T ⟨t, ht⟩ := by
  simp [orderedTreeAt, ht]

@[simp]
theorem orderedTreeAt_last (d k : ℕ)
    (T : Fin (k + 1) → OrderedRootedTree d) :
    orderedTreeAt d (k + 1) T k = T (Fin.last k) := by
  rw [orderedTreeAt_eq d (k + 1) T (by omega)]
  congr

theorem orderedTreeAt_prefix (d k : ℕ)
    (T : Fin (k + 1) → OrderedRootedTree d)
    {t : ℕ} (ht : t < k) :
    orderedTreeAt d (k + 1) T t =
      orderedTreeAt d k (fun i ↦ T i.castSucc) t := by
  rw [orderedTreeAt_eq d (k + 1) T (by omega),
    orderedTreeAt_eq d k (fun i ↦ T i.castSucc) ht]
  congr

/-- The component-matched comparison process for a varying tree schedule. -/
def orderedTreeProcessComponentPair
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MatchedComponentPair (OrthogonalDetComponent (d + 1) 1) :=
  iterateSweepPairsRelabel
    (fun t ↦ correctedOrderedTreeComponentParityCouplingKernel
      d hd (orderedTreeAt d m T t))
    (processComponentFactor d m hd A)
    (processComponentFactorParity d m A)
    m (initialComponentPair d hd (processInitialMatrix d m A x))

theorem orderedTreeProcessComponentPair_succ
    (d k : ℕ) (hd : 1 ≤ d)
    (T : Fin (k + 1) → OrderedRootedTree d)
    (A : Fin (k + 2) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    orderedTreeProcessComponentPair d (k + 1) hd T A x =
      sweepPairThenFactorRelabel
        (correctedOrderedTreeComponentParityCouplingKernel
          d hd (T (Fin.last k)))
        (correctedOrthogonalDeterministicIsometry d hd
          (A (Fin.last (k + 1))))
        (orthogonalMatrixParity (A (Fin.last (k + 1))))
        (orderedTreeProcessComponentPair d k hd
          (fun i ↦ T i.castSucc) (fun i ↦ A i.castSucc) x) := by
  unfold orderedTreeProcessComponentPair
  change sweepPairThenFactorRelabel
      (correctedOrderedTreeComponentParityCouplingKernel d hd
        (orderedTreeAt d (k + 1) T k))
      (processComponentFactor d (k + 1) hd A k)
      (processComponentFactorParity d (k + 1) A k)
      (iterateSweepPairsRelabel
        (fun t ↦ correctedOrderedTreeComponentParityCouplingKernel d hd
          (orderedTreeAt d (k + 1) T t))
        (processComponentFactor d (k + 1) hd A)
        (processComponentFactorParity d (k + 1) A)
        k (initialComponentPair d hd
          (processInitialMatrix d (k + 1) A x))) = _
  rw [orderedTreeAt_last,
    show processComponentFactor d (k + 1) hd A k =
      correctedOrthogonalDeterministicIsometry d hd
        (A (Fin.last (k + 1))) by simp [processComponentFactor],
    show processComponentFactorParity d (k + 1) A k =
      orthogonalMatrixParity (A (Fin.last (k + 1))) by
        simp [processComponentFactorParity]]
  congr 1
  have hiterate := iterateSweepPairsRelabel_congr_of_lt
    (fun t ↦ correctedOrderedTreeComponentParityCouplingKernel d hd
      (orderedTreeAt d (k + 1) T t))
    (fun t ↦ correctedOrderedTreeComponentParityCouplingKernel d hd
      (orderedTreeAt d k (fun i ↦ T i.castSucc) t))
    (processComponentFactor d (k + 1) hd A)
    (processComponentFactor d k hd (fun i ↦ A i.castSucc))
    (processComponentFactorParity d (k + 1) A)
    (processComponentFactorParity d k (fun i ↦ A i.castSucc))
    (initialComponentPair d hd (processInitialMatrix d (k + 1) A x)) k
    (fun t ht ↦ by rw [orderedTreeAt_prefix d k T ht])
    (fun t ht ↦ by
      simp only [processComponentFactor]
      rw [processInsertionAt_prefix d k A ht])
    (fun t ht ↦ by
      simp only [processComponentFactorParity]
      rw [processInsertionAt_prefix d k A ht])
  simpa [processInitialMatrix] using hiterate

/-! ## Concrete law recurrence -/

/-- One tree-sweep-law update followed by a deterministic insertion. -/
def orderedTreeSweepUpdate (d : ℕ) (T : OrderedRootedTree d)
    (a : OrthogonalMatrix (d + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    ProbabilityMeasure (OrthogonalMatrix (d + 1)) :=
  (mu.prod (orderedTreeSweepLaw d T)).map
    (measurable_samplerSweepUpdateOutput d a).aemeasurable

theorem orderedTreeSweepUpdate_eq_map_randomLeftLaw
    (d : ℕ) (T : OrderedRootedTree d)
    (a : OrthogonalMatrix (d + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    orderedTreeSweepUpdate d T a mu =
      (samplerRandomLeftLaw (orderedTreeSweepLaw d T) mu).map
        (measurable_samplerLeftMul d a).aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [orderedTreeSweepUpdate, samplerRandomLeftLaw,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (measurable_samplerLeftMul d a) measurable_mul]
  rw [← Measure.prod_swap]
  rw [Measure.map_map
    (measurable_samplerSweepUpdateOutput d a) measurable_swap]
  congr 1
  funext p
  simp [samplerSweepUpdateOutput, samplerLeftMul, Function.comp_def, mul_assoc]

theorem orderedTreeProcessOutput_snoc
    (d k : ℕ) (T : Fin (k + 1) → OrderedRootedTree d)
    (A : Fin (k + 2) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (omega : (Fin k → SweepRandomness d) × SweepRandomness d) :
    orderedTreeProcessOutput d (k + 1) T A x
        ((finSnocEquiv (SweepRandomness d) k).symm omega) =
      A (Fin.last (k + 1)) *
        orderedTreeSweepFactor d (T (Fin.last k)) omega.2 *
        orderedTreeProcessOutput d k (fun i ↦ T i.castSucc)
          (fun i ↦ A i.castSucc) x omega.1 := by
  unfold orderedTreeProcessOutput
  rw [List.finRange_succ_last, List.foldl_append, List.foldl_map]
  simp [finSnocEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply, mul_assoc]
  rfl

theorem orderedTreeProcessLaw_succ_eq_orderedTreeSweepUpdate
    (d k : ℕ) (T : Fin (k + 1) → OrderedRootedTree d)
    (A : Fin (k + 2) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    orderedTreeProcessLaw d (k + 1) T A x =
      orderedTreeSweepUpdate d (T (Fin.last k)) (A (Fin.last (k + 1)))
        (orderedTreeProcessLaw d k (fun i ↦ T i.castSucc)
          (fun i ↦ A i.castSucc) x) := by
  let split : ProcessRandomness d (k + 1) →
      (Fin k → SweepRandomness d) × SweepRandomness d :=
    finSnocEquiv (SweepRandomness d) k
  let priorOutput : (Fin k → SweepRandomness d) → OrthogonalMatrix (d + 1) :=
    orderedTreeProcessOutput d k (fun i ↦ T i.castSucc)
      (fun i ↦ A i.castSucc) x
  let lastOutput : (Fin k → SweepRandomness d) × SweepRandomness d →
      OrthogonalMatrix (d + 1) := fun omega ↦
    A (Fin.last (k + 1)) *
      orderedTreeSweepFactor d (T (Fin.last k)) omega.2 * priorOutput omega.1
  have hsplit : MeasurePreserving split
      (processParameterLaw d (k + 1) : Measure (ProcessRandomness d (k + 1)))
      ((processParameterLaw d k : Measure (ProcessRandomness d k)).prod
        (sweepParameterLaw d : Measure (SweepRandomness d))) := by
    simpa [split, processParameterLaw] using
      measurePreserving_finSnocEquiv
        (sweepParameterLaw d : Measure (SweepRandomness d)) k
  have hlast : Measurable lastOutput := by
    exact (measurable_const.mul
      ((measurable_orderedTreeSweepFactor d (T (Fin.last k))).comp
        measurable_snd)).mul
      ((measurable_orderedTreeProcessOutput d k (fun i ↦ T i.castSucc)
        (fun i ↦ A i.castSucc) x).comp measurable_fst)
  have hfun : orderedTreeProcessOutput d (k + 1) T A x =
      lastOutput ∘ split := by
    funext omega
    have h := orderedTreeProcessOutput_snoc d k T A x
      (finSnocEquiv (SweepRandomness d) k omega)
    simpa [lastOutput, priorOutput, split] using h
  apply ProbabilityMeasure.toMeasure_injective
  simp only [orderedTreeProcessLaw, ProbabilityMeasure.toMeasure_map]
  rw [hfun]
  rw [← Measure.map_map hlast hsplit.measurable, hsplit.map_eq]
  simp only [orderedTreeSweepUpdate, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod, orderedTreeSweepLaw]
  rw [Measure.map_prod_map _ _
    (measurable_orderedTreeProcessOutput d k (fun i ↦ T i.castSucc)
      (fun i ↦ A i.castSucc) x)
    (measurable_orderedTreeSweepFactor d (T (Fin.last k)))]
  rw [Measure.map_map
    (measurable_samplerSweepUpdateOutput d (A (Fin.last (k + 1))))
    ((measurable_orderedTreeProcessOutput d k (fun i ↦ T i.castSucc)
      (fun i ↦ A i.castSucc) x).prodMap
      (measurable_orderedTreeSweepFactor d (T (Fin.last k))))]
  rfl

/-! ## Exact component realization and stationarity -/

theorem realizedLeft_orderedTreeSweepPairThenFactorRelabel
    (d : ℕ) (hd : 1 ≤ d) (T : OrderedRootedTree d)
    (a : OrthogonalMatrix (d + 1))
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    (sweepPairThenFactorRelabel
        (correctedOrderedTreeComponentParityCouplingKernel d hd T)
        (correctedOrthogonalDeterministicIsometry d hd a)
        (orthogonalMatrixParity a) L).realizedLeft
          (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd) =
      orderedTreeSweepUpdate d T a
        (L.realizedLeft (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd)) := by
  change decodedComponentMixture d hd
      ((correctedOrthogonalDeterministicIsometry d hd a).applyPairRelabel
        (orthogonalMatrixParity a)
        ((correctedOrderedTreeComponentParityCouplingKernel d hd T).fullSweepPair L)).weight
      ((correctedOrthogonalDeterministicIsometry d hd a).applyPairRelabel
        (orthogonalMatrixParity a)
        ((correctedOrderedTreeComponentParityCouplingKernel d hd T).fullSweepPair L)).weight_sum
      ((correctedOrthogonalDeterministicIsometry d hd a).applyPairRelabel
        (orthogonalMatrixParity a)
        ((correctedOrderedTreeComponentParityCouplingKernel d hd T).fullSweepPair L)).left = _
  rw [decodedComponentMixture_applyPairRelabel_left]
  change (decodedComponentMixture d hd ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum
      ((correctedOrderedTreeComponentParityCouplingKernel d hd T).fullSweepPair L).left).map
        (measurable_samplerLeftMul d a).aemeasurable = _
  rw [decodedComponentMixture_orderedTreeFullSweepPair_left]
  rw [MatchedComponentPair.realizedLeft_eq_decodedComponentMixture]
  exact (orderedTreeSweepUpdate_eq_map_randomLeftLaw d T a _).symm

theorem orderedTreeProcessComponentPair_realizedLeft_eq
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).realizedLeft
        (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      orderedTreeProcessLaw d m T A x := by
  induction m with
  | zero =>
      apply ProbabilityMeasure.toMeasure_injective
      simp only [orderedTreeProcessComponentPair, iterateSweepPairsRelabel,
        processInitialMatrix, orderedTreeProcessLaw,
        ProbabilityMeasure.toMeasure_map, processParameterLaw,
        ProbabilityMeasure.toMeasure_pi]
      rw [Measure.pi_of_empty,
        Measure.map_dirac'
          (measurable_orderedTreeProcessOutput d 0 T A x)]
      simpa [MeasureTheory.diracProba, ProbabilityMeasure.coe_mk] using
        congrArg ProbabilityMeasure.toMeasure
        (initialComponentPair_realizedLeft d hd (A 0 * x))
  | succ k ih =>
      rw [orderedTreeProcessComponentPair_succ]
      rw [realizedLeft_orderedTreeSweepPairThenFactorRelabel]
      rw [ih]
      exact (orderedTreeProcessLaw_succ_eq_orderedTreeSweepUpdate d k T A x).symm

theorem orderedTreeProcessComponentPair_hasConstantRight
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).HasConstantRight
      (haarProbability (OrthogonalDetComponent (d + 1) 1)) := by
  apply MatchedComponentPair.hasConstantRight_iterateSweepPairsRelabel
  · intro sigma
    rfl
  · intro t parity
    exact correctedOrderedTreeComponentSweepKernel_preserves_componentHaar
      d hd (orderedTreeAt d m T t) parity
  · intro t
    exact correctedOrthogonalDeterministicIsometry_preserves_componentHaar
      d hd (processInsertionAt d m A t)

theorem orderedTreeProcessComponentPair_weight_eq_fair
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).weight =
      ParityCouplingKernel.fairWeight := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact MatchedComponentPair.iterateSweepPairsRelabel_weight_succ _ _ _ _ k

theorem orderedTreeProcessComponentPair_realizedRight_eq_haar
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (orderedTreeProcessComponentPair d m hd T A x).realizedRight
        (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      haarProbability (OrthogonalMatrix (d + 1)) := by
  exact MatchedComponentPair.realizedRight_eq_orthogonalHaar_of_fair_constant
    d hd (orderedTreeProcessComponentPair d m hd T A x)
    (orderedTreeProcessComponentPair_weight_eq_fair d m hd hm T A x)
    (orderedTreeProcessComponentPair_hasConstantRight d m hd T A x)

/-! ## Conditional-on-one-step-analytic-fact global theorem -/

theorem orderedTreeProcessComponentPair_wasserstein_le
    (d m : ℕ) (hd : 1 ≤ d)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d hd S) :
    (orderedTreeProcessComponentPair d m hd T A x).wasserstein ≤
      (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
        ENNReal.ofReal (intrinsicDiameterBound (d + 1)) := by
  calc
    (orderedTreeProcessComponentPair d m hd T A x).wasserstein ≤
        (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          (initialComponentPair d hd
            (processInitialMatrix d m A x)).wasserstein := by
      unfold orderedTreeProcessComponentPair
      exact componentWasserstein_iterateSweepPairsRelabel_le
        (fun t ↦ correctedOrderedTreeComponentParityCouplingKernel
          d hd (orderedTreeAt d m T t))
        (processComponentFactor d m hd A)
        (processComponentFactorParity d m A)
        (initialComponentPair d hd (processInitialMatrix d m A x))
        (contractionRateNNReal (d + 1))
        (fun t ↦ hcontract (orderedTreeAt d m T t))
        m
    _ ≤ (contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
        ENNReal.ofReal (intrinsicDiameterBound (d + 1)) :=
      mul_le_mul_of_nonneg_left
        (initialComponentPair_wasserstein_le d hd
          (processInitialMatrix d m A x)
          (ENNReal.ofReal (intrinsicDiameterBound (d + 1)))
          (orthogonalDetComponent_edist_le_intrinsicDiameterBound (d + 1)))
        bot_le

/-- The complete process-to-Wasserstein transfer for a varying ordered-tree
schedule.  Its sole analytic input is the sharp one-step contraction, stated
uniformly over the trees that may occur in the schedule. -/
theorem orderedTree_normalized_rate_bound_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
  rw [← orderedTreeProcessComponentPair_realizedLeft_eq d m (by omega) T A x,
    ← orderedTreeProcessComponentPair_realizedRight_eq_haar
      d m (by omega) hm T A x]
  calc
    normalizedWasserstein 2 (d + 1)
        ((orderedTreeProcessComponentPair d m (by omega) T A x).realizedLeft
          (componentParityDecodeRealization d (by omega))
          (measurable_componentParityDecodeRealization d (by omega)))
        ((orderedTreeProcessComponentPair d m (by omega) T A x).realizedRight
          (componentParityDecodeRealization d (by omega))
          (measurable_componentParityDecodeRealization d (by omega))) ≤
      ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        (orderedTreeProcessComponentPair d m (by omega) T A x).wasserstein :=
      normalizedWasserstein_componentRealization_le d (by omega) _
    _ ≤ ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
        ((contractionRateNNReal (d + 1) : ℝ≥0∞) ^ m *
          ENNReal.ofReal (intrinsicDiameterBound (d + 1))) :=
      mul_le_mul_of_nonneg_left
        (orderedTreeProcessComponentPair_wasserstein_le
          d m (by omega) T A x hcontract) bot_le
    _ = ENNReal.ofReal
        (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) := by
      rw [ENNReal.coe_nnreal_eq, coe_contractionRateNNReal]
      rw [← ENNReal.ofReal_pow (contractionRate_nonneg (d + 1)) m]
      rw [show ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
          (ENNReal.ofReal (contractionRate (d + 1) ^ m) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) =
          (ENNReal.ofReal (normalizedComparisonFactor (d + 1)) *
            ENNReal.ofReal (intrinsicDiameterBound (d + 1))) *
              ENNReal.ofReal (contractionRate (d + 1) ^ m) by ac_rfl]
      rw [← ENNReal.ofReal_mul (normalizedComparisonFactor_nonneg (d + 1))]
      rw [comparison_mul_intrinsicDiameterBound]
      rw [ENNReal.ofReal_mul (diameterConstant_nonneg (d + 1))]

/-- Exponential form of the conditional varying-tree bound. -/
theorem orderedTree_normalized_exponential_bound_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  exact (orderedTree_normalized_rate_bound_of_contraction
    d m hd hm T A x hcontract).trans
      (ENNReal.ofReal_le_ofReal
        (diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)))

/-- The sharp rate together with the universal independent-Haar `sqrt 2`
cap. -/
theorem orderedTree_normalized_upper_min_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) := by
  apply le_min
  · exact normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
      (by omega) (orderedTreeProcessLaw d m T A x)
  · exact orderedTree_normalized_rate_bound_of_contraction
      d m hd hm T A x hcontract

/-- Exponential majorant inside the minimum. -/
theorem orderedTree_normalized_upper_min_exp_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  apply le_min
  · exact normalizedWasserstein_two_orthogonalHaar_le_sqrt_two
      (by omega) (orderedTreeProcessLaw d m T A x)
  · exact orderedTree_normalized_exponential_bound_of_contraction
      d m hd hm T A x hcontract

/-- Unnormalized Frobenius form of the sharp-rate estimate. -/
theorem orderedTree_frobenius_rate_bound_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
          (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m) :=
      mul_le_mul_of_nonneg_left
        (orderedTree_normalized_rate_bound_of_contraction
          d m hd hm T A x hcontract) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      rw [← mul_assoc,
        sqrt_mul_diameterConstant (by omega : 1 ≤ d + 1)]

/-- Unnormalized Frobenius exponential estimate. -/
theorem orderedTree_frobenius_exponential_bound_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
  rw [frobeniusWasserstein_eq_sqrt_mul_normalized (by omega)]
  calc
    ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
          (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal (Real.sqrt (d + 1 : ℕ)) *
        ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left
        (orderedTree_normalized_exponential_bound_of_contraction
          d m hd hm T A x hcontract) bot_le
    _ = ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))) := by
      rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      congr 1
      ring

/-- The four finite upper inequalities in the manuscript, reduced to the
single concrete ordered-tree one-step contraction property. -/
theorem orderedTree_manuscript_wasserstein_upper_of_contraction
    (d m : ℕ) (hd : 2 ≤ d) (hm : 0 < m)
    (T : Fin m → OrderedRootedTree d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1))
    (hcontract : ∀ S : OrderedRootedTree d,
      OrderedTreeSharpComponentContraction d (by omega) S) :
    (normalizedWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m))) ∧
    (min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (diameterConstant (d + 1) * contractionRate (d + 1) ^ m)) ≤
      min (ENNReal.ofReal (Real.sqrt 2))
        (ENNReal.ofReal
          (Real.pi * Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ))))) ∧
    (frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (2 * ((d + 1) / 2 : ℕ)) *
          contractionRate (d + 1) ^ m)) ∧
    (frobeniusWasserstein 2 (d + 1) (orderedTreeProcessLaw d m T A x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      ENNReal.ofReal
        (Real.pi * Real.sqrt (d + 1 : ℕ) *
          Real.exp (-(m : ℝ) / ((d + 1 : ℕ) : ℝ)))) := by
  refine ⟨orderedTree_normalized_upper_min_of_contraction
      d m hd hm T A x hcontract, ?_,
    orderedTree_frobenius_rate_bound_of_contraction
      d m hd hm T A x hcontract,
    orderedTree_frobenius_exponential_bound_of_contraction
      d m hd hm T A x hcontract⟩
  exact min_le_min le_rfl <| ENNReal.ofReal_le_ofReal <|
    diameter_mul_contraction_pow_le (n := d + 1) (m := m) (by omega)

end

end RotationMixing

import RotationMixing.ComponentStationarity

/-!
# The concrete sampler as an iteration on determinant-one components

This file fixes the chronological indexing of the deterministic insertions
and defines the matched component pair whose label-aware realization is the
sampler.  The comparison conditionals are proved to remain component Haar,
and their positive-depth realization is full ambient Haar.
-/

open MeasureTheory

namespace RotationMixing

noncomputable section

/-- An iteration only depends on the kernel, factor, and parity schedules at
indices strictly below its depth. -/
theorem iterateSweepPairsRelabel_congr_of_lt
    {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    (K K' : ℕ → ParityCouplingKernel α)
    (F F' : ℕ → DeterministicIsometry α)
    (parity parity' : ℕ → Bool)
    (L : MatchedComponentPair α) (m : ℕ)
    (hK : ∀ t < m, K t = K' t)
    (hF : ∀ t < m, F t = F' t)
    (hparity : ∀ t < m, parity t = parity' t) :
    iterateSweepPairsRelabel K F parity m L =
      iterateSweepPairsRelabel K' F' parity' m L := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change sweepPairThenFactorRelabel (K m) (F m) (parity m)
          (iterateSweepPairsRelabel K F parity m L) =
        sweepPairThenFactorRelabel (K' m) (F' m) (parity' m)
          (iterateSweepPairsRelabel K' F' parity' m L)
      rw [hK m (by omega), hF m (by omega), hparity m (by omega)]
      rw [ih (fun t ht ↦ hK t (by omega))
        (fun t ht ↦ hF t (by omega))
        (fun t ht ↦ hparity t (by omega))]

/-- The deterministic insertion following sweep `t`; the fallback value is
irrelevant because the iteration only queries indices below `m`. -/
def processInsertionAt (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1)) (t : ℕ) :
    OrthogonalMatrix (d + 1) :=
  if ht : t < m then A ⟨t + 1, by omega⟩ else 1

theorem processInsertionAt_eq (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    {t : ℕ} (ht : t < m) :
    processInsertionAt d m A t = A ⟨t + 1, by omega⟩ := by
  simp [processInsertionAt, ht]

@[simp]
theorem processInsertionAt_last (d k : ℕ)
    (A : Fin (k + 2) → OrthogonalMatrix (d + 1)) :
    processInsertionAt d (k + 1) A k = A (Fin.last (k + 1)) := by
  rw [processInsertionAt_eq d (k + 1) A (by omega)]
  congr

/-- Restricting a longer insertion schedule to its prefix does not alter any
insertion queried before the shorter depth. -/
theorem processInsertionAt_prefix (d k : ℕ)
    (A : Fin (k + 2) → OrthogonalMatrix (d + 1))
    {t : ℕ} (ht : t < k) :
    processInsertionAt d (k + 1) A t =
      processInsertionAt d k (fun i ↦ A i.castSucc) t := by
  rw [processInsertionAt_eq d (k + 1) A (by omega),
    processInsertionAt_eq d k (fun i ↦ A i.castSucc) ht]
  congr

/-- The corrected component isometry corresponding to the insertion after
sweep `t`. -/
def processComponentFactor (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (t : ℕ) : DeterministicIsometry (OrthogonalDetComponent (d + 1) 1) :=
  correctedOrthogonalDeterministicIsometry d hd (processInsertionAt d m A t)

/-- The determinant-label toggle corresponding to the insertion after sweep
`t`. -/
def processComponentFactorParity (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1)) (t : ℕ) : Bool :=
  orthogonalMatrixParity (processInsertionAt d m A t)

/-- The initial ambient state `A₀ x`. -/
def processInitialMatrix (d m : ℕ)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) : OrthogonalMatrix (d + 1) :=
  A 0 * x

/-- The fully iterated matched pair on the determinant-one component. -/
def processComponentPair (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    MatchedComponentPair (OrthogonalDetComponent (d + 1) 1) :=
  iterateSweepPairsRelabel
    (fun _ ↦ correctedComponentParityCouplingKernel d hd)
    (processComponentFactor d m hd A)
    (processComponentFactorParity d m A)
    m (initialComponentPair d hd (processInitialMatrix d m A x))

/-- The component iteration has the same last-step recursion as the concrete
sampler: first run the prefix, then sweep once and apply the final insertion. -/
theorem processComponentPair_succ
    (d k : ℕ) (hd : 1 ≤ d)
    (A : Fin (k + 2) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    processComponentPair d (k + 1) hd A x =
      sweepPairThenFactorRelabel
        (correctedComponentParityCouplingKernel d hd)
        (correctedOrthogonalDeterministicIsometry d hd
          (A (Fin.last (k + 1))))
        (orthogonalMatrixParity (A (Fin.last (k + 1))))
        (processComponentPair d k hd (fun i ↦ A i.castSucc) x) := by
  unfold processComponentPair
  change sweepPairThenFactorRelabel
      (correctedComponentParityCouplingKernel d hd)
      (processComponentFactor d (k + 1) hd A k)
      (processComponentFactorParity d (k + 1) A k)
      (iterateSweepPairsRelabel
        (fun _ ↦ correctedComponentParityCouplingKernel d hd)
        (processComponentFactor d (k + 1) hd A)
        (processComponentFactorParity d (k + 1) A)
        k
        (initialComponentPair d hd
          (processInitialMatrix d (k + 1) A x))) = _
  rw [show processComponentFactor d (k + 1) hd A k =
      correctedOrthogonalDeterministicIsometry d hd
        (A (Fin.last (k + 1))) by
    simp [processComponentFactor],
    show processComponentFactorParity d (k + 1) A k =
      orthogonalMatrixParity (A (Fin.last (k + 1))) by
    simp [processComponentFactorParity]]
  congr 1
  have hiterate := iterateSweepPairsRelabel_congr_of_lt
    (fun _ ↦ correctedComponentParityCouplingKernel d hd)
    (fun _ ↦ correctedComponentParityCouplingKernel d hd)
    (processComponentFactor d (k + 1) hd A)
    (processComponentFactor d k hd (fun i ↦ A i.castSucc))
    (processComponentFactorParity d (k + 1) A)
    (processComponentFactorParity d k (fun i ↦ A i.castSucc))
    (initialComponentPair d hd (processInitialMatrix d (k + 1) A x)) k
    (fun _ _ ↦ rfl)
    (fun t ht ↦ by
      simp only [processComponentFactor]
      rw [processInsertionAt_prefix d k A ht])
    (fun t ht ↦ by
      simp only [processComponentFactorParity]
      rw [processInsertionAt_prefix d k A ht])
  simpa [processInitialMatrix] using hiterate

/-! ## Exact realization of the left endpoint -/

/-- The label-aware realization notation is definitionally the decoded
component mixture used by the concrete kernel calculations. -/
theorem MatchedComponentPair.realizedLeft_eq_decodedComponentMixture
    (d : ℕ) (hd : 1 ≤ d)
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    L.realizedLeft (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      decodedComponentMixture d hd L.weight L.weight_sum L.left := rfl

/-- One corrected fair component sweep followed by the corrected insertion
realizes as the sampler's one-step update. -/
theorem realizedLeft_sweepPairThenFactorRelabel_eq_samplerSweepUpdate
    (d : ℕ) (hd : 1 ≤ d) (a : OrthogonalMatrix (d + 1))
    (L : MatchedComponentPair (OrthogonalDetComponent (d + 1) 1)) :
    (sweepPairThenFactorRelabel
        (correctedComponentParityCouplingKernel d hd)
        (correctedOrthogonalDeterministicIsometry d hd a)
        (orthogonalMatrixParity a) L).realizedLeft
          (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd) =
      samplerSweepUpdate d a
        (L.realizedLeft (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd)) := by
  change decodedComponentMixture d hd
      ((correctedOrthogonalDeterministicIsometry d hd a).applyPairRelabel
        (orthogonalMatrixParity a)
        ((correctedComponentParityCouplingKernel d hd).fullSweepPair L)).weight
      ((correctedOrthogonalDeterministicIsometry d hd a).applyPairRelabel
        (orthogonalMatrixParity a)
        ((correctedComponentParityCouplingKernel d hd).fullSweepPair L)).weight_sum
      ((correctedOrthogonalDeterministicIsometry d hd a).applyPairRelabel
        (orthogonalMatrixParity a)
        ((correctedComponentParityCouplingKernel d hd).fullSweepPair L)).left = _
  rw [decodedComponentMixture_applyPairRelabel_left]
  change (decodedComponentMixture d hd
      ParityCouplingKernel.fairWeight
      ParityCouplingKernel.fairWeight_sum
      ((correctedComponentParityCouplingKernel d hd).fullSweepPair L).left).map
        (measurable_samplerLeftMul d a).aemeasurable = _
  rw [decodedComponentMixture_fullSweepPair_left]
  rw [MatchedComponentPair.realizedLeft_eq_decodedComponentMixture]
  exact (samplerSweepUpdate_eq_map_randomLeftLaw d a _).symm

/-- The left endpoint of the fully iterated matched component pair is exactly
the concrete sampler law, with no abstract certificate or omitted first
sweep. -/
theorem processComponentPair_realizedLeft_eq_processLaw
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).realizedLeft
        (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      processLaw d m A x := by
  induction m with
  | zero =>
      rw [processLaw_eq_samplerProcessLawRec]
      change (initialComponentPair d hd (A 0 * x)).realizedLeft
          (componentParityDecodeRealization d hd)
          (measurable_componentParityDecodeRealization d hd) =
        MeasureTheory.diracProba (A 0 * x)
      simpa [processComponentPair, iterateSweepPairsRelabel,
        processInitialMatrix] using
        initialComponentPair_realizedLeft d hd
          (processInitialMatrix d 0 A x)
  | succ k ih =>
      rw [processComponentPair_succ]
      rw [realizedLeft_sweepPairThenFactorRelabel_eq_samplerSweepUpdate]
      rw [ih]
      exact (processLaw_succ_eq_samplerSweepUpdate d k A x).symm

/-- At every depth, all comparison conditionals remain component Haar. -/
theorem processComponentPair_hasConstantRight
    (d m : ℕ) (hd : 1 ≤ d)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).HasConstantRight
      (haarProbability (OrthogonalDetComponent (d + 1) 1)) := by
  apply MatchedComponentPair.hasConstantRight_iterateSweepPairsRelabel
  · intro sigma
    rfl
  · intro t parity
    exact correctedComponentParityCouplingKernel_preserves_componentHaar
      d hd parity
  · intro t
    exact correctedOrthogonalDeterministicIsometry_preserves_componentHaar
      d hd (processInsertionAt d m A t)

/-- Every positive-depth concrete component pair has fair external
determinant weights. -/
theorem processComponentPair_weight_eq_fair
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).weight =
      ParityCouplingKernel.fairWeight := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact MatchedComponentPair.iterateSweepPairsRelabel_weight_succ _ _ _ _ k

/-- At positive depth, the label-aware realization of the comparison side is
exactly normalized Haar probability on the full orthogonal group. -/
theorem processComponentPair_realizedRight_eq_haar
    (d m : ℕ) (hd : 1 ≤ d) (hm : 0 < m)
    (A : Fin (m + 1) → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    (processComponentPair d m hd A x).realizedRight
        (componentParityDecodeRealization d hd)
        (measurable_componentParityDecodeRealization d hd) =
      haarProbability (OrthogonalMatrix (d + 1)) := by
  exact MatchedComponentPair.realizedRight_eq_orthogonalHaar_of_fair_constant
    d hd (processComponentPair d m hd A x)
    (processComponentPair_weight_eq_fair d m hd hm A x)
    (processComponentPair_hasConstantRight d m hd A x)

end

end RotationMixing

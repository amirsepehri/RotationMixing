import RotationMixing.OrderedTreeMixingTimes

/-!
# Monotonicity in the number of sweeps

An additional independent sweep cannot increase Wasserstein distance from
Haar.  The proof couples the two inputs optimally (up to the infimum), uses
the same random left factor for both, and then applies the same deterministic
insertion.  Left multiplication is an isometry for the Frobenius metric and
Haar is stationary under every such random-left update.
-/

open MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius

namespace RotationMixing

noncomputable section

/-! ## Shared-random-factor transport -/

theorem edist_orthogonal_mul_left {n : ℕ}
    (A U V : OrthogonalMatrix n) :
    edist (A * U) (A * V) = edist U V := by
  simp only [edist_dist]
  change ENNReal.ofReal (frobeniusDistance (A * U) (A * V)) =
    ENNReal.ofReal (frobeniusDistance U V)
  rw [frobeniusDistance_mul_left]

/-- Sharing a random left factor preserves every transport `p`-cost when
left multiplication is an isometry. -/
theorem sharedRandomLeftCoupling_pCost_eq_of_edist_mul_left
    {G : Type*} [PseudoEMetricSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [SecondCountableTopology G]
    [Group G] [MeasurableMul₂ G]
    {p : ℕ} (hleft : ∀ a x y : G, edist (a * x) (a * y) = edist x y)
    (kappa : ProbabilityMeasure G) {mu nu : ProbabilityMeasure G}
    (pi : Coupling mu nu) :
    (sharedRandomLeftCoupling kappa pi).pCost p = pi.pCost p := by
  let output : G × (G × G) → G × G := fun z ↦
    (z.1 * z.2.1, z.1 * z.2.2)
  have houtput : Measurable output := by
    dsimp only [output]
    fun_prop
  have hcost : Measurable (fun z : G × (G × G) ↦
      edist (output z).1 (output z).2 ^ p) :=
    (measurable_edist.comp houtput).pow_const p
  rw [Coupling.pCost, Coupling.pCost]
  change
    (∫⁻ z, edist z.1 z.2 ^ p ∂Measure.map
      output
      ((kappa : Measure G).prod (pi.joint : Measure (G × G)))) = _
  rw [lintegral_map
    (μ := (kappa : Measure G).prod (pi.joint : Measure (G × G)))
    (g := output) (measurable_edist.pow_const p) houtput]
  rw [lintegral_prod _ hcost.aemeasurable]
  dsimp only [output, Prod.fst, Prod.snd]
  simp_rw [hleft]
  simp

/-- Random left multiplication by a shared factor is nonexpansive for every
Wasserstein exponent whenever left multiplication is isometric. -/
theorem wasserstein_randomLeftLaw_le_of_edist_mul_left
    {G : Type*} [PseudoEMetricSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] [SecondCountableTopology G]
    [Group G] [MeasurableMul₂ G]
    (p : ℕ) (hleft : ∀ a x y : G, edist (a * x) (a * y) = edist x y)
    (kappa mu nu : ProbabilityMeasure G) :
    wasserstein p (randomLeftLaw kappa mu) (randomLeftLaw kappa nu) ≤
      wasserstein p mu nu := by
  rw [wasserstein, wasserstein]
  apply ENNReal.rpow_le_rpow
  · simp only [optimalCost, sInf_range]
    apply le_iInf
    intro pi
    refine iInf_le_of_le (sharedRandomLeftCoupling kappa pi) ?_
    exact
      (sharedRandomLeftCoupling_pCost_eq_of_edist_mul_left
        hleft kappa pi).le
  · positivity

/-- The lower-level sampler spelling of random-left multiplication is
definitionally the generic spelling used by the shared coupling. -/
theorem samplerRandomLeftLaw_eq_randomLeftLaw
    {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G]
    (kappa mu : ProbabilityMeasure G) :
    samplerRandomLeftLaw kappa mu = randomLeftLaw kappa mu :=
  rfl

/-- Absorb a deterministic insertion into the law of the random left
factor. -/
theorem randomLeftLaw_map_samplerLeftMul
    (n : ℕ) (a : OrthogonalMatrix (n + 1))
    (kappa mu : ProbabilityMeasure (OrthogonalMatrix (n + 1))) :
    (randomLeftLaw kappa mu).map
        (measurable_samplerLeftMul n a).aemeasurable =
      randomLeftLaw
        (kappa.map (measurable_samplerLeftMul n a).aemeasurable) mu := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [randomLeftLaw, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod]
  rw [Measure.map_map (measurable_samplerLeftMul n a) measurable_mul]
  have hprod :
      (Measure.map (samplerLeftMul n a)
          (kappa : Measure (OrthogonalMatrix (n + 1)))).prod
          (mu : Measure (OrthogonalMatrix (n + 1))) =
        Measure.map
          (Prod.map (samplerLeftMul n a)
            (id : OrthogonalMatrix (n + 1) → OrthogonalMatrix (n + 1)))
          ((kappa : Measure (OrthogonalMatrix (n + 1))).prod
            (mu : Measure (OrthogonalMatrix (n + 1)))) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map
        (kappa : Measure (OrthogonalMatrix (n + 1)))
        (mu : Measure (OrthogonalMatrix (n + 1)))
        (measurable_samplerLeftMul n a) measurable_id)
  rw [hprod]
  rw [Measure.map_map measurable_mul
    ((measurable_samplerLeftMul n a).prodMap measurable_id)]
  congr 1
  funext z
  simp [samplerLeftMul, mul_assoc]

/-- The state-first sampler update is random left multiplication by the law
of the inserted sweep factor. -/
theorem samplerSweepUpdate_eq_randomLeftLaw_insertedFactor
    (n : ℕ) (a : OrthogonalMatrix (n + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (n + 1))) :
    samplerSweepUpdate n a mu =
      randomLeftLaw
        ((sweepLaw n).map
          (measurable_samplerLeftMul n a).aemeasurable) mu := by
  rw [samplerSweepUpdate_eq_map_randomLeftLaw,
    samplerRandomLeftLaw_eq_randomLeftLaw]
  exact randomLeftLaw_map_samplerLeftMul n a (sweepLaw n) mu

/-- Multiplying normalized Haar on the left by an arbitrary independent
orthogonal random factor leaves it unchanged. -/
theorem randomLeftLaw_orthogonalHaar
    (n : ℕ) (kappa : ProbabilityMeasure (OrthogonalMatrix n)) :
    randomLeftLaw kappa (haarProbability (OrthogonalMatrix n)) =
      haarProbability (OrthogonalMatrix n) := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun z : OrthogonalMatrix n × OrthogonalMatrix n ↦
      z.1 * z.2)
      ((kappa : Measure (OrthogonalMatrix n)).prod
        (haarProbability (OrthogonalMatrix n) :
          Measure (OrthogonalMatrix n))) =
    (haarProbability (OrthogonalMatrix n) : Measure (OrthogonalMatrix n))
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_mul]
  rw [lintegral_prod _ (by fun_prop)]
  have hinner (a : OrthogonalMatrix n) :
      (∫⁻ b, f (a * b) ∂(haarProbability (OrthogonalMatrix n) :
          Measure (OrthogonalMatrix n))) =
        ∫⁻ b, f b ∂(haarProbability (OrthogonalMatrix n) :
          Measure (OrthogonalMatrix n)) := by
    calc
      (∫⁻ b, f (a * b) ∂(haarProbability (OrthogonalMatrix n) :
          Measure (OrthogonalMatrix n))) =
          ∫⁻ b, f b ∂Measure.map (fun b : OrthogonalMatrix n ↦ a * b)
            (haarProbability (OrthogonalMatrix n) :
              Measure (OrthogonalMatrix n)) := by
            rw [lintegral_map hf (measurable_const_mul a)]
      _ = ∫⁻ b, f b ∂(haarProbability (OrthogonalMatrix n) :
          Measure (OrthogonalMatrix n)) := by
            have hmap :
                Measure.map (fun b : OrthogonalMatrix n ↦ a * b)
                    (haarProbability (OrthogonalMatrix n) :
                      Measure (OrthogonalMatrix n)) =
                  (haarProbability (OrthogonalMatrix n) :
                    Measure (OrthogonalMatrix n)) := by
              simpa only [ProbabilityMeasure.toMeasure_map] using
                congrArg ProbabilityMeasure.toMeasure
                  (haarProbability_map_mul_left (OrthogonalMatrix n) a)
            rw [hmap]
  simp_rw [hinner]
  simp

theorem samplerRandomLeftLaw_orthogonalHaar
    (n : ℕ) (kappa : ProbabilityMeasure (OrthogonalMatrix n)) :
    samplerRandomLeftLaw kappa (haarProbability (OrthogonalMatrix n)) =
      haarProbability (OrthogonalMatrix n) := by
  rw [samplerRandomLeftLaw_eq_randomLeftLaw,
    randomLeftLaw_orthogonalHaar]

/-- Concrete orthogonal-group form of shared-random-factor
nonexpansiveness.  The explicit instances keep the Frobenius metric and its
Borel measurable structure synchronized. -/
theorem wasserstein_randomLeftLaw_orthogonal_le
    (p n : ℕ)
    (kappa mu nu : ProbabilityMeasure (OrthogonalMatrix n)) :
    wasserstein p (randomLeftLaw kappa mu) (randomLeftLaw kappa nu) ≤
      wasserstein p mu nu := by
  exact
    @wasserstein_randomLeftLaw_le_of_edist_mul_left
      (OrthogonalMatrix n)
      (orthogonalGroupMetricSpace n).toPseudoEMetricSpace
      (orthogonalGroupMeasurableSpace n)
      (@BorelSpace.opensMeasurable _ _ _
        (orthogonalGroupBorelSpace n))
      (orthogonalGroupSecondCountableTopology n)
      inferInstance inferInstance p
      (fun A U V ↦ edist_orthogonal_mul_left A U V) kappa mu nu

/-- Random left multiplication cannot increase Frobenius Wasserstein
distance from orthogonal Haar. -/
theorem frobeniusWasserstein_randomLeftLaw_haar_le
    (p n : ℕ) (kappa mu : ProbabilityMeasure (OrthogonalMatrix n)) :
    frobeniusWasserstein p n (randomLeftLaw kappa mu)
        (haarProbability (OrthogonalMatrix n)) ≤
      frobeniusWasserstein p n mu
        (haarProbability (OrthogonalMatrix n)) := by
  unfold frobeniusWasserstein
  calc
    wasserstein p (randomLeftLaw kappa mu)
        (haarProbability (OrthogonalMatrix n)) =
      wasserstein p (randomLeftLaw kappa mu)
        (randomLeftLaw kappa
          (haarProbability (OrthogonalMatrix n))) := by
            rw [randomLeftLaw_orthogonalHaar]
    _ ≤ wasserstein p mu (haarProbability (OrthogonalMatrix n)) :=
      wasserstein_randomLeftLaw_orthogonal_le p n kappa mu
        (haarProbability (OrthogonalMatrix n))

/-- Random left multiplication cannot increase normalized Wasserstein
distance from orthogonal Haar. -/
theorem normalizedWasserstein_randomLeftLaw_haar_le
    (p n : ℕ) (kappa mu : ProbabilityMeasure (OrthogonalMatrix n)) :
    normalizedWasserstein p n (randomLeftLaw kappa mu)
        (haarProbability (OrthogonalMatrix n)) ≤
      normalizedWasserstein p n mu
        (haarProbability (OrthogonalMatrix n)) := by
  unfold normalizedWasserstein
  exact ENNReal.div_le_div_right
    (frobeniusWasserstein_randomLeftLaw_haar_le p n kappa mu) _

/-- A sampler sweep followed by an arbitrary deterministic insertion cannot
increase Frobenius Wasserstein distance from Haar. -/
theorem frobeniusWasserstein_samplerSweepUpdate_haar_le
    (p n : ℕ) (a : OrthogonalMatrix (n + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (n + 1))) :
    frobeniusWasserstein p (n + 1) (samplerSweepUpdate n a mu)
        (haarProbability (OrthogonalMatrix (n + 1))) ≤
      frobeniusWasserstein p (n + 1) mu
        (haarProbability (OrthogonalMatrix (n + 1))) := by
  rw [samplerSweepUpdate_eq_randomLeftLaw_insertedFactor]
  exact frobeniusWasserstein_randomLeftLaw_haar_le p (n + 1)
    ((sweepLaw n).map (measurable_samplerLeftMul n a).aemeasurable) mu

theorem normalizedWasserstein_samplerSweepUpdate_haar_le
    (p n : ℕ) (a : OrthogonalMatrix (n + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (n + 1))) :
    normalizedWasserstein p (n + 1) (samplerSweepUpdate n a mu)
        (haarProbability (OrthogonalMatrix (n + 1))) ≤
      normalizedWasserstein p (n + 1) mu
        (haarProbability (OrthogonalMatrix (n + 1))) := by
  unfold normalizedWasserstein
  exact ENNReal.div_le_div_right
    (frobeniusWasserstein_samplerSweepUpdate_haar_le p n a mu) _

/-! ## A fixed infinite insertion schedule -/

/-- The Frobenius Wasserstein distance from Haar is nonincreasing at each
successive sweep of a fixed infinite insertion schedule. -/
theorem frobeniusWasserstein_processLaw_succ_haar_le
    (p d m : ℕ) (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein p (d + 1)
        (processLaw d (m + 1) (insertionPrefix A (m + 1)) x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      frobeniusWasserstein p (d + 1)
        (processLaw d m (insertionPrefix A m) x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hlast : insertionPrefix A (m + 1) (Fin.last (m + 1)) =
      A (m + 1) := rfl
  have hprefix :
      (fun i : Fin (m + 1) ↦ insertionPrefix A (m + 1) i.castSucc) =
        insertionPrefix A m := rfl
  rw [processLaw_succ_eq_samplerSweepUpdate]
  rw [hlast, hprefix]
  exact frobeniusWasserstein_samplerSweepUpdate_haar_le p d (A (m + 1))
    (processLaw d m (insertionPrefix A m) x)

/-- The normalized Wasserstein distance from Haar is nonincreasing at each
successive sweep of a fixed infinite insertion schedule. -/
theorem normalizedWasserstein_processLaw_succ_haar_le
    (p d m : ℕ) (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein p (d + 1)
        (processLaw d (m + 1) (insertionPrefix A (m + 1)) x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      normalizedWasserstein p (d + 1)
        (processLaw d m (insertionPrefix A m) x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hlast : insertionPrefix A (m + 1) (Fin.last (m + 1)) =
      A (m + 1) := rfl
  have hprefix :
      (fun i : Fin (m + 1) ↦ insertionPrefix A (m + 1) i.castSucc) =
        insertionPrefix A m := rfl
  rw [processLaw_succ_eq_samplerSweepUpdate]
  rw [hlast, hprefix]
  exact normalizedWasserstein_samplerSweepUpdate_haar_le p d (A (m + 1))
    (processLaw d m (insertionPrefix A m) x)

/-- For every fixed start, the Frobenius Wasserstein distance from Haar is
antitone in the number of sweeps. -/
theorem frobeniusWasserstein_processLaw_haar_antitone
    (p d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Antitone (fun m ↦ frobeniusWasserstein p (d + 1)
      (processLaw d m (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1)))) :=
  antitone_nat_of_succ_le fun m ↦
    frobeniusWasserstein_processLaw_succ_haar_le p d m A x

/-- For every fixed start, normalized Wasserstein distance from Haar is
antitone in the number of sweeps. -/
theorem normalizedWasserstein_processLaw_haar_antitone
    (p d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Antitone (fun m ↦ normalizedWasserstein p (d + 1)
      (processLaw d m (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1)))) :=
  antitone_nat_of_succ_le fun m ↦
    normalizedWasserstein_processLaw_succ_haar_le p d m A x

/-- Worst-start normalized `W₂` accuracy persists for one more sweep. -/
theorem normalizedSweepAccurate_succ
    {d : ℕ} {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (h : NormalizedSweepAccurate d A eps m) :
    NormalizedSweepAccurate d A eps (m + 1) := by
  intro x
  exact (normalizedWasserstein_processLaw_succ_haar_le 2 d m A x).trans
    (h x)

/-- Worst-start Frobenius `W₂` accuracy persists for one more sweep. -/
theorem frobeniusSweepAccurate_succ
    {d : ℕ} {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (h : FrobeniusSweepAccurate d A eps m) :
    FrobeniusSweepAccurate d A eps (m + 1) := by
  intro x
  exact (frobeniusWasserstein_processLaw_succ_haar_le 2 d m A x).trans
    (h x)

/-- Normalized sweep accuracy is upward closed in the sweep count. -/
theorem normalizedSweepAccurate_monotone
    (d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    Monotone (NormalizedSweepAccurate d A eps) :=
  monotone_nat_of_le_succ fun _ ↦ normalizedSweepAccurate_succ

/-- Frobenius sweep accuracy is upward closed in the sweep count. -/
theorem frobeniusSweepAccurate_monotone
    (d : ℕ) (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    Monotone (FrobeniusSweepAccurate d A eps) :=
  monotone_nat_of_le_succ fun _ ↦ frobeniusSweepAccurate_succ

theorem normalizedSweepAccurate_of_le
    {d : ℕ} {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    {m k : ℕ} (hmk : m ≤ k) (h : NormalizedSweepAccurate d A eps m) :
    NormalizedSweepAccurate d A eps k :=
  normalizedSweepAccurate_monotone d A eps hmk h

theorem frobeniusSweepAccurate_of_le
    {d : ℕ} {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞}
    {m k : ℕ} (hmk : m ≤ k) (h : FrobeniusSweepAccurate d A eps m) :
    FrobeniusSweepAccurate d A eps k :=
  frobeniusSweepAccurate_monotone d A eps hmk h

/-! ## A varying ordered-tree schedule -/

/-- An ordered-tree sweep with its deterministic insertion is random left
multiplication by the law of the inserted tree-sweep factor. -/
theorem orderedTreeSweepUpdate_eq_randomLeftLaw_insertedFactor
    (d : ℕ) (T : OrderedRootedTree d)
    (a : OrthogonalMatrix (d + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    orderedTreeSweepUpdate d T a mu =
      randomLeftLaw
        ((orderedTreeSweepLaw d T).map
          (measurable_samplerLeftMul d a).aemeasurable) mu := by
  rw [orderedTreeSweepUpdate_eq_map_randomLeftLaw,
    samplerRandomLeftLaw_eq_randomLeftLaw]
  exact randomLeftLaw_map_samplerLeftMul d a (orderedTreeSweepLaw d T) mu

/-- One ordered-tree sweep cannot increase Frobenius Wasserstein distance
from Haar. -/
theorem frobeniusWasserstein_orderedTreeSweepUpdate_haar_le
    (p d : ℕ) (T : OrderedRootedTree d)
    (a : OrthogonalMatrix (d + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    frobeniusWasserstein p (d + 1) (orderedTreeSweepUpdate d T a mu)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      frobeniusWasserstein p (d + 1) mu
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  rw [orderedTreeSweepUpdate_eq_randomLeftLaw_insertedFactor]
  exact frobeniusWasserstein_randomLeftLaw_haar_le p (d + 1)
    ((orderedTreeSweepLaw d T).map
      (measurable_samplerLeftMul d a).aemeasurable) mu

/-- One ordered-tree sweep cannot increase normalized Wasserstein distance
from Haar. -/
theorem normalizedWasserstein_orderedTreeSweepUpdate_haar_le
    (p d : ℕ) (T : OrderedRootedTree d)
    (a : OrthogonalMatrix (d + 1))
    (mu : ProbabilityMeasure (OrthogonalMatrix (d + 1))) :
    normalizedWasserstein p (d + 1) (orderedTreeSweepUpdate d T a mu)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      normalizedWasserstein p (d + 1) mu
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  unfold normalizedWasserstein
  exact ENNReal.div_le_div_right
    (frobeniusWasserstein_orderedTreeSweepUpdate_haar_le p d T a mu) _

/-- Along fixed infinite tree and insertion schedules, Frobenius Wasserstein
distance from Haar decreases at every sweep. -/
theorem frobeniusWasserstein_orderedTreeProcessLaw_succ_haar_le
    (p d m : ℕ) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    frobeniusWasserstein p (d + 1)
        (orderedTreeProcessLaw d (m + 1) (orderedTreePrefix T (m + 1))
          (insertionPrefix A (m + 1)) x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      frobeniusWasserstein p (d + 1)
        (orderedTreeProcessLaw d m (orderedTreePrefix T m)
          (insertionPrefix A m) x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  have hlastT : orderedTreePrefix T (m + 1) (Fin.last m) = T m := rfl
  have hlastA : insertionPrefix A (m + 1) (Fin.last (m + 1)) =
      A (m + 1) := rfl
  have hprefixT :
      (fun i : Fin m ↦ orderedTreePrefix T (m + 1) i.castSucc) =
        orderedTreePrefix T m := rfl
  have hprefixA :
      (fun i : Fin (m + 1) ↦ insertionPrefix A (m + 1) i.castSucc) =
        insertionPrefix A m := rfl
  rw [orderedTreeProcessLaw_succ_eq_orderedTreeSweepUpdate]
  rw [hlastT, hlastA, hprefixT, hprefixA]
  exact frobeniusWasserstein_orderedTreeSweepUpdate_haar_le p d (T m)
    (A (m + 1))
    (orderedTreeProcessLaw d m (orderedTreePrefix T m)
      (insertionPrefix A m) x)

/-- Along fixed infinite tree and insertion schedules, normalized
Wasserstein distance from Haar decreases at every sweep. -/
theorem normalizedWasserstein_orderedTreeProcessLaw_succ_haar_le
    (p d m : ℕ) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    normalizedWasserstein p (d + 1)
        (orderedTreeProcessLaw d (m + 1) (orderedTreePrefix T (m + 1))
          (insertionPrefix A (m + 1)) x)
        (haarProbability (OrthogonalMatrix (d + 1))) ≤
      normalizedWasserstein p (d + 1)
        (orderedTreeProcessLaw d m (orderedTreePrefix T m)
          (insertionPrefix A m) x)
        (haarProbability (OrthogonalMatrix (d + 1))) := by
  unfold normalizedWasserstein
  exact ENNReal.div_le_div_right
    (frobeniusWasserstein_orderedTreeProcessLaw_succ_haar_le p d m T A x) _

/-- For every fixed start and pair of infinite schedules, Frobenius
Wasserstein distance from Haar is antitone in the sweep count. -/
theorem frobeniusWasserstein_orderedTreeProcessLaw_haar_antitone
    (p d : ℕ) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Antitone (fun m ↦ frobeniusWasserstein p (d + 1)
      (orderedTreeProcessLaw d m (orderedTreePrefix T m)
        (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1)))) :=
  antitone_nat_of_succ_le fun m ↦
    frobeniusWasserstein_orderedTreeProcessLaw_succ_haar_le p d m T A x

/-- For every fixed start and pair of infinite schedules, normalized
Wasserstein distance from Haar is antitone in the sweep count. -/
theorem normalizedWasserstein_orderedTreeProcessLaw_haar_antitone
    (p d : ℕ) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1))
    (x : OrthogonalMatrix (d + 1)) :
    Antitone (fun m ↦ normalizedWasserstein p (d + 1)
      (orderedTreeProcessLaw d m (orderedTreePrefix T m)
        (insertionPrefix A m) x)
      (haarProbability (OrthogonalMatrix (d + 1)))) :=
  antitone_nat_of_succ_le fun m ↦
    normalizedWasserstein_orderedTreeProcessLaw_succ_haar_le p d m T A x

/-- Varying-tree normalized `W₂` accuracy persists for one more sweep. -/
theorem orderedTreeNormalizedSweepAccurate_succ
    {d : ℕ} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (h : OrderedTreeNormalizedSweepAccurate d T A eps m) :
    OrderedTreeNormalizedSweepAccurate d T A eps (m + 1) := by
  intro x
  exact
    (normalizedWasserstein_orderedTreeProcessLaw_succ_haar_le
      2 d m T A x).trans (h x)

/-- Varying-tree Frobenius `W₂` accuracy persists for one more sweep. -/
theorem orderedTreeFrobeniusSweepAccurate_succ
    {d : ℕ} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m : ℕ}
    (h : OrderedTreeFrobeniusSweepAccurate d T A eps m) :
    OrderedTreeFrobeniusSweepAccurate d T A eps (m + 1) := by
  intro x
  exact
    (frobeniusWasserstein_orderedTreeProcessLaw_succ_haar_le
      2 d m T A x).trans (h x)

/-- Varying-tree normalized accuracy is upward closed in the sweep count. -/
theorem orderedTreeNormalizedSweepAccurate_monotone
    (d : ℕ) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    Monotone (OrderedTreeNormalizedSweepAccurate d T A eps) :=
  monotone_nat_of_le_succ fun _ ↦ orderedTreeNormalizedSweepAccurate_succ

/-- Varying-tree Frobenius accuracy is upward closed in the sweep count. -/
theorem orderedTreeFrobeniusSweepAccurate_monotone
    (d : ℕ) (T : ℕ → OrderedRootedTree d)
    (A : ℕ → OrthogonalMatrix (d + 1)) (eps : ℝ≥0∞) :
    Monotone (OrderedTreeFrobeniusSweepAccurate d T A eps) :=
  monotone_nat_of_le_succ fun _ ↦ orderedTreeFrobeniusSweepAccurate_succ

theorem orderedTreeNormalizedSweepAccurate_of_le
    {d : ℕ} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m k : ℕ}
    (hmk : m ≤ k) (h : OrderedTreeNormalizedSweepAccurate d T A eps m) :
    OrderedTreeNormalizedSweepAccurate d T A eps k :=
  orderedTreeNormalizedSweepAccurate_monotone d T A eps hmk h

theorem orderedTreeFrobeniusSweepAccurate_of_le
    {d : ℕ} {T : ℕ → OrderedRootedTree d}
    {A : ℕ → OrthogonalMatrix (d + 1)} {eps : ℝ≥0∞} {m k : ℕ}
    (hmk : m ≤ k) (h : OrderedTreeFrobeniusSweepAccurate d T A eps m) :
    OrderedTreeFrobeniusSweepAccurate d T A eps k :=
  orderedTreeFrobeniusSweepAccurate_monotone d T A eps hmk h

end

end RotationMixing

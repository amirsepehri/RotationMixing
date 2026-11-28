import RotationMixing.LocalToGlobal
import RotationMixing.KernelContraction
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Set Filter
open ProbabilityTheory
open scoped ENNReal NNReal BigOperators Topology

namespace RotationMixing

universe u v

noncomputable section

/-- The action of a Markov kernel on an input probability measure. -/
def markovKernelAction {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (mu : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  ⟨K ∘ₘ (mu : Measure X), by infer_instance⟩

@[simp]
theorem markovKernelAction_dirac {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (x : X) :
    markovKernelAction K (MeasureTheory.diracProba x) =
      LocalToGlobal.kernelPointLaw K x := by
  apply ProbabilityMeasure.toMeasure_injective
  simp [markovKernelAction, LocalToGlobal.kernelPointLaw,
    MeasureTheory.diracProba, Measure.dirac_bind, Kernel.measurable]

/-- Weak continuity of point laws implies weak continuity of the induced
affine action on all probability measures. -/
theorem continuous_markovKernelAction {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : Continuous (LocalToGlobal.kernelPointLaw K)) :
    Continuous (markovKernelAction K) := by
  rw [ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral]
  intro f
  let g : C(X, ℝ) :=
    ⟨fun x => ∫ y, f y ∂K x,
      (ProbabilityMeasure.continuous_integral_continuousMap f).comp hK⟩
  have hg := ProbabilityMeasure.continuous_integral_continuousMap g
  convert hg using 1
  funext mu
  have hfout : Integrable (fun y : Y => f y) (K ∘ₘ (mu : Measure X)) :=
    f.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfpair : Integrable (fun z : X × Y => f z.2)
      ((mu : Measure X) ⊗ₘ K) :=
    (Measure.integrable_compProd_snd_iff f.continuous.aestronglyMeasurable).2 hfout
  change (∫ y, f y ∂K ∘ₘ (mu : Measure X)) = _
  rw [← Measure.snd_compProd]
  rw [Measure.snd]
  rw [integral_map measurable_snd.aemeasurable
    f.continuous.aestronglyMeasurable]
  rw [Measure.integral_compProd hfpair]
  rfl

/-- Squared-distance cost of an arbitrary probability law on pairs. -/
def jointCostSq {X : Type u} [PseudoMetricSpace X] [MeasurableSpace X]
    (rho : ProbabilityMeasure (X × X)) : ℝ≥0∞ :=
  ∫⁻ z : X × X, (nndist z.1 z.2 : ℝ≥0∞) ^ 2
    ∂(rho : Measure (X × X))

theorem continuous_jointCostSq {X : Type u} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] :
    Continuous (jointCostSq : ProbabilityMeasure (X × X) → ℝ≥0∞) := by
  let c : C(X × X, ℝ≥0) :=
    ⟨fun z => nndist z.1 z.2 ^ 2, continuous_nndist.pow 2⟩
  change Continuous (fun rho : ProbabilityMeasure (X × X) =>
    ∫⁻ z : X × X, (nndist z.1 z.2 : ℝ≥0∞) ^ 2 ∂rho)
  simpa only [c, ContinuousMap.coe_mk, ENNReal.coe_pow] using
    (ProbabilityMeasure.continuous_lintegral_continuousMap c)

theorem jointCostSq_eq_pCost {X : Type u} [PseudoMetricSpace X]
    [MeasurableSpace X] {mu nu : ProbabilityMeasure X}
    (pi : Coupling mu nu) :
    jointCostSq pi.joint = pi.pCost 2 := by
  simp [jointCostSq, Coupling.pCost, edist_dist]

/-- Probability laws on pairs with prescribed marginals. -/
def couplingJointSet {X : Type u} [MeasurableSpace X]
    (mu nu : ProbabilityMeasure X) : Set (ProbabilityMeasure (X × X)) :=
  {rho | rho.map measurable_fst.aemeasurable = mu ∧
    rho.map measurable_snd.aemeasurable = nu}

theorem isClosed_couplingJointSet {X : Type u} [TopologicalSpace X]
    [T2Space X] [HasOuterApproxClosed X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (mu nu : ProbabilityMeasure X) :
    IsClosed (couplingJointSet mu nu) := by
  exact
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
      (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)

theorem couplingJointSet_nonempty {X : Type u} [MeasurableSpace X]
    (mu nu : ProbabilityMeasure X) : (couplingJointSet mu nu).Nonempty := by
  exact ⟨(Coupling.product mu nu).joint,
    (Coupling.product mu nu).map_fst, (Coupling.product mu nu).map_snd⟩

theorem isCompact_couplingJointSet {X : Type u} [TopologicalSpace X]
    [T2Space X] [HasOuterApproxClosed X] [CompactSpace X]
    [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (mu nu : ProbabilityMeasure X) : IsCompact (couplingJointSet mu nu) := by
  exact (isClosed_couplingJointSet mu nu).isCompact

/-- On a compact metric space the infimum in the transport problem is attained. -/
theorem exists_optimalCoupling {X : Type u} [MetricSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (mu nu : ProbabilityMeasure X) :
    ∃ pi : Coupling mu nu, pi.pCost 2 = optimalCost 2 mu nu := by
  obtain ⟨rho, hrho, hmin⟩ :=
    (isCompact_couplingJointSet mu nu).exists_isMinOn
      (couplingJointSet_nonempty mu nu) continuous_jointCostSq.continuousOn
  let pi : Coupling mu nu := ⟨rho, hrho.1, hrho.2⟩
  refine ⟨pi, le_antisymm ?_ (optimalCost_le_pCost 2 pi)⟩
  apply le_optimalCost 2
  intro eta
  rw [← jointCostSq_eq_pCost pi, ← jointCostSq_eq_pCost eta]
  change jointCostSq rho ≤ jointCostSq eta.joint
  exact hmin ⟨eta.map_fst, eta.map_snd⟩

theorem markovKernelAction_probabilityMixture_dirac
    {X : Type u} {Y : Type v} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (x : ι → X) :
    markovKernelAction K
        (probabilityMixture w hw (fun i ↦ MeasureTheory.diracProba (x i))) =
      probabilityMixture w hw (fun i ↦ LocalToGlobal.kernelPointLaw K (x i)) := by
  apply ProbabilityMeasure.toMeasure_injective
  ext s hs
  simp only [markovKernelAction, ProbabilityMeasure.coe_mk,
    probabilityMixture_toMeasure, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.smul_apply, smul_eq_mul]
  rw [Measure.bind_apply hs]
  · rw [lintegral_finsetSum_measure]
    apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_smul_measure]
    simp [MeasureTheory.diracProba, LocalToGlobal.kernelPointLaw]
  · exact K.aemeasurable

/-- Choose the first centre whose open ball contains the point.  The recursion
makes the selector Borel without any measurable-selection theorem. -/
noncomputable def listBallQuantizer {Z : Type*} [PseudoMetricSpace Z]
    (default : Z) (e : ℝ) (l : List Z) : Z → Z := by
  classical
  induction l with
  | nil => exact fun _ ↦ default
  | cons a l ih => exact fun z ↦ if z ∈ Metric.ball a e then a else ih z

theorem measurable_listBallQuantizer {Z : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] (default : Z) (e : ℝ) (l : List Z) :
    Measurable (listBallQuantizer default e l) := by
  classical
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
      change Measurable (fun z : Z ↦
        if z ∈ Metric.ball a e then a else listBallQuantizer default e l z)
      exact (measurable_const : Measurable (fun _ : Z ↦ a)).ite
        Metric.isOpen_ball.measurableSet ih

theorem finite_range_listBallQuantizer {Z : Type*} [PseudoMetricSpace Z]
    (default : Z) (e : ℝ) (l : List Z) :
    (range (listBallQuantizer default e l)).Finite := by
  classical
  induction l with
  | nil => exact Set.finite_range_const
  | cons a l ih =>
      simpa [listBallQuantizer] using
        (Set.finite_range_ite
          (p := fun z : Z ↦ z ∈ Metric.ball a e)
          Set.finite_range_const ih)

theorem listBallQuantizer_dist_lt {Z : Type*} [PseudoMetricSpace Z]
    (default : Z) (e : ℝ) (l : List Z) (z : Z)
    (hz : ∃ a ∈ l, z ∈ Metric.ball a e) :
    dist z (listBallQuantizer default e l z) < e := by
  classical
  induction l with
  | nil => simp at hz
  | cons a l ih =>
      by_cases hza : z ∈ Metric.ball a e
      · have hdist := Metric.mem_ball.mp hza
        simpa [listBallQuantizer, hza] using hdist
      · simp only [List.mem_cons] at hz
        obtain ⟨b, hb | hb, hzb⟩ := hz
        · subst b
          exact (hza hzb).elim
        · simpa [listBallQuantizer, hza] using ih ⟨b, hb, hzb⟩

/-- Every compact metric space admits finite-range Borel quantizers uniformly
within any prescribed positive radius. -/
theorem exists_finiteRange_measurable_approximation
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] {e : ℝ} (he : 0 < e) :
    ∃ T : Z → Z, Measurable T ∧ (range T).Finite ∧ ∀ z, dist z (T z) < e := by
  obtain ⟨t, ht_univ, ht_finite, ht_cover⟩ :=
    finite_cover_balls_of_compact (X := Z) isCompact_univ he
  let l : List Z := ht_finite.toFinset.toList
  let z0 : Z := Classical.choice (show Nonempty Z from inferInstance)
  let T : Z → Z := listBallQuantizer z0 e l
  refine ⟨T, by simpa [T] using measurable_listBallQuantizer z0 e l,
    by simpa [T] using finite_range_listBallQuantizer z0 e l, ?_⟩
  intro z
  apply listBallQuantizer_dist_lt z0 e l z
  have hz : z ∈ ⋃ a ∈ t, Metric.ball a e := ht_cover (by simp)
  simp only [mem_iUnion] at hz
  obtain ⟨a, ha⟩ := hz
  obtain ⟨hat, hza⟩ := ha
  exact ⟨a, by simpa [l] using hat, hza⟩

/-- Atomic weights of a probability law on a finite measurable space. -/
def atomWeight {ι : Type*} [MeasurableSpace ι]
    (tau : ProbabilityMeasure ι) (i : ι) : ℝ≥0 := tau {i}

theorem atomWeight_sum {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (tau : ProbabilityMeasure ι) :
    ∑ i, atomWeight tau i = 1 := by
  apply NNReal.eq
  simp only [NNReal.coe_sum, atomWeight,
    ← ProbabilityMeasure.measureReal_eq_coe_coeFn]
  simpa using (sum_measureReal_singleton
    (μ := (tau : Measure ι)) (s := Finset.univ))

/-- A probability law on a finite space is the convex sum of its atoms. -/
theorem probabilityMixture_atomWeight_dirac {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (tau : ProbabilityMeasure ι) :
    probabilityMixture (atomWeight tau) (atomWeight_sum tau)
        (fun i ↦ MeasureTheory.diracProba i) = tau := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  rw [probabilityMixture_toMeasure]
  ext s hs
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, MeasureTheory.diracProba, ProbabilityMeasure.coe_mk]
  have hs_eq : (↑s.toFinite.toFinset : Set ι) = s := by ext; simp
  conv_rhs => rw [← hs_eq]
  rw [← sum_measure_singleton
    (μ := (tau : Measure ι)) (s := s.toFinite.toFinset)]
  simp only [atomWeight, Measure.dirac_apply' _ hs,
    ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    Set.indicator_apply, Pi.one_apply, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- Uniformly near-identity measurable quantizers push every law weakly back
to itself. -/
theorem tendsto_map_of_dist_lt_one_div
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (rho : ProbabilityMeasure Z) (T : ℕ → Z → Z)
    (hT_meas : ∀ n, Measurable (T n))
    (hT_close : ∀ n z, dist z (T n z) < 1 / ((n + 1 : ℕ) : ℝ)) :
    Tendsto (fun n ↦ rho.map (hT_meas n).aemeasurable) atTop (𝓝 rho) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hpoint (z : Z) : Tendsto (fun n ↦ T n z) atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.2
    have hzero : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      by simpa [Nat.cast_add, Nat.cast_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact squeeze_zero (fun n ↦ dist_nonneg)
      (fun n ↦ by simpa [dist_comm] using (hT_close n z).le) hzero
  have hint := tendsto_integral_of_dominated_convergence
    (μ := (rho : Measure Z)) (F := fun n z ↦ f (T n z)) (f := fun z ↦ f z)
    (fun _ ↦ ‖f‖)
    (fun n ↦ f.continuous.aestronglyMeasurable.comp_measurable (hT_meas n))
    (integrable_const ‖f‖)
    (fun n ↦ Eventually.of_forall fun z ↦ f.norm_coe_le_norm (T n z))
    (Eventually.of_forall fun z ↦ f.continuous.continuousAt.tendsto.comp (hpoint z))
  convert hint using 1
  funext n
  rw [ProbabilityMeasure.toMeasure_map]
  exact integral_map (hT_meas n).aemeasurable f.continuous.aestronglyMeasurable

/-- A fixed sequence of finite Borel quantizers on a compact metric space. -/
noncomputable def compactQuantizer
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) : Z → Z :=
  Classical.choose (exists_finiteRange_measurable_approximation
    (Z := Z) (e := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity))

theorem compactQuantizer_measurable
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) : Measurable (compactQuantizer Z n) :=
  (Classical.choose_spec (exists_finiteRange_measurable_approximation
    (Z := Z) (e := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity))).1

theorem compactQuantizer_finite_range
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) :
    (range (compactQuantizer Z n)).Finite :=
  (Classical.choose_spec (exists_finiteRange_measurable_approximation
    (Z := Z) (e := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity))).2.1

theorem compactQuantizer_dist_lt
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) (z : Z) :
    dist z (compactQuantizer Z n z) < 1 / ((n + 1 : ℕ) : ℝ) :=
  (Classical.choose_spec (exists_finiteRange_measurable_approximation
    (Z := Z) (e := 1 / ((n + 1 : ℕ) : ℝ)) (by positivity))).2.2 z

/-- The finite set of values of the `n`-th compact quantizer. -/
def compactQuantizerIndex
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) := range (compactQuantizer Z n)

noncomputable instance compactQuantizerIndex.fintype
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) : Fintype (compactQuantizerIndex Z n) :=
  (compactQuantizer_finite_range Z n).fintype

def compactQuantizerCode
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) (z : Z) : compactQuantizerIndex Z n :=
  ⟨compactQuantizer Z n z, mem_range_self z⟩

theorem compactQuantizerCode_measurable
    (Z : Type u) [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (n : ℕ) : Measurable (compactQuantizerCode Z n) :=
  (compactQuantizer_measurable Z n).subtype_mk

/-- The finite atomic approximation obtained by quantizing a compactly
supported probability law. -/
noncomputable def compactAtomicApprox
    {Z : Type u} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (rho : ProbabilityMeasure Z) (n : ℕ) :
    ProbabilityMeasure Z :=
  let tau := rho.map (compactQuantizerCode_measurable Z n).aemeasurable
  probabilityMixture (atomWeight tau) (atomWeight_sum tau)
    (fun i ↦ MeasureTheory.diracProba (i : Z))

theorem compactAtomicApprox_eq_map
    {Z : Type u} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (rho : ProbabilityMeasure Z) (n : ℕ) :
    compactAtomicApprox rho n =
      rho.map (compactQuantizer_measurable Z n).aemeasurable := by
  let q : Z → compactQuantizerIndex Z n := compactQuantizerCode Z n
  have hq : Measurable q := compactQuantizerCode_measurable Z n
  let tau : ProbabilityMeasure (compactQuantizerIndex Z n) := rho.map hq.aemeasurable
  have hdecomp := probabilityMixture_atomWeight_dirac tau
  have hmap := congrArg
    (fun eta : ProbabilityMeasure (compactQuantizerIndex Z n) ↦
      eta.map measurable_subtype_coe.aemeasurable) hdecomp
  rw [probabilityMixture_map (atomWeight tau) (atomWeight_sum tau)
    (fun i ↦ MeasureTheory.diracProba i) measurable_subtype_coe] at hmap
  have hdirac (i : compactQuantizerIndex Z n) :
      (MeasureTheory.diracProba i).map measurable_subtype_coe.aemeasurable =
        MeasureTheory.diracProba (i : Z) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map ((↑) : compactQuantizerIndex Z n → Z) (Measure.dirac i) =
      Measure.dirac (i : Z)
    exact Measure.map_dirac' measurable_subtype_coe i
  simp_rw [hdirac] at hmap
  have hleft : compactAtomicApprox rho n =
      tau.map measurable_subtype_coe.aemeasurable := by
    simpa [compactAtomicApprox, tau, q] using hmap
  rw [hleft]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change Measure.map ((↑) : compactQuantizerIndex Z n → Z)
      (Measure.map q (rho : Measure Z)) =
    Measure.map (compactQuantizer Z n) (rho : Measure Z)
  rw [Measure.map_map measurable_subtype_coe hq]
  rfl

theorem tendsto_compactAtomicApprox
    {Z : Type u} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (rho : ProbabilityMeasure Z) :
    Tendsto (compactAtomicApprox rho) atTop (𝓝 rho) := by
  have h := tendsto_map_of_dist_lt_one_div rho (compactQuantizer Z)
    (compactQuantizer_measurable Z) (compactQuantizer_dist_lt Z)
  exact h.congr' (Eventually.of_forall fun n ↦ (compactAtomicApprox_eq_map rho n).symm)

/-- A chosen optimal squared-cost coupling on a compact metric space. -/
noncomputable def compactOptimalCoupling
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (mu nu : ProbabilityMeasure X) :
    Coupling mu nu := Classical.choose (exists_optimalCoupling mu nu)

@[simp]
theorem compactOptimalCoupling_pCost
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (mu nu : ProbabilityMeasure X) :
    (compactOptimalCoupling mu nu).pCost 2 = optimalCost 2 mu nu :=
  Classical.choose_spec (exists_optimalCoupling mu nu)

theorem jointCostSq_probabilityMixture_dirac
    {X : Type u} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X]
    {ι : Type*} [Fintype ι] (w : ι → ℝ≥0) (hw : ∑ i, w i = 1)
    (z : ι → X × X) :
    jointCostSq (probabilityMixture w hw
      (fun i ↦ MeasureTheory.diracProba (z i))) =
      ∑ i, (w i : ℝ≥0∞) * edist (z i).1 (z i).2 ^ 2 := by
  rw [jointCostSq]
  change (∫⁻ p, (nndist p.1 p.2 : ℝ≥0∞) ^ 2 ∂
    (∑ i, (w i : ℝ≥0∞) • Measure.dirac (z i))) = _
  rw [lintegral_finsetSum_measure]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_smul_measure]
  rw [lintegral_dirac' (z i)]
  · simp [edist_dist]
  · have hm : Measurable (fun a : X × X ↦ nndist a.1 a.2 ^ 2) :=
      (continuous_nndist.pow 2).measurable
    have hc := measurable_coe_nnreal_ennreal.comp hm
    convert hc using 1
    funext a
    exact (ENNReal.coe_pow (nndist a.1 a.2) 2).symm

/-- The law on the finite quantizer range used to discretize a joint law. -/
noncomputable def compactIndexLaw
    {Z : Type u} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Nonempty Z] (rho : ProbabilityMeasure Z) (n : ℕ) :
    ProbabilityMeasure (compactQuantizerIndex Z n) :=
  rho.map (compactQuantizerCode_measurable Z n).aemeasurable

noncomputable def finiteKernelLeft
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) : ProbabilityMeasure Y :=
  by
    letI : Nonempty (X × X) := rho.nonempty
    let tau := compactIndexLaw rho n
    exact probabilityMixture (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ LocalToGlobal.kernelPointLaw K (i : X × X).1)

noncomputable def finiteKernelRight
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) : ProbabilityMeasure Y :=
  by
    letI : Nonempty (X × X) := rho.nonempty
    let tau := compactIndexLaw rho n
    exact probabilityMixture (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ LocalToGlobal.kernelPointLaw K (i : X × X).2)

/-- Mix the finitely many chosen optimal point-law couplings over the atomic
approximation of a source joint law. -/
noncomputable def finiteKernelCoupling
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) :
    Coupling (finiteKernelLeft K rho n) (finiteKernelRight K rho n) :=
  by
    letI : Nonempty (X × X) := rho.nonempty
    let tau := compactIndexLaw rho n
    exact Coupling.mixture (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ LocalToGlobal.kernelPointLaw K (i : X × X).1)
      (fun i ↦ LocalToGlobal.kernelPointLaw K (i : X × X).2)
      (fun i ↦ compactOptimalCoupling
        (LocalToGlobal.kernelPointLaw K (i : X × X).1)
        (LocalToGlobal.kernelPointLaw K (i : X × X).2))

theorem finiteKernelLeft_eq_action_map_fst
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) :
    finiteKernelLeft K rho n = markovKernelAction K
      ((compactAtomicApprox rho n).map measurable_fst.aemeasurable) := by
  let tau := compactIndexLaw rho n
  have hsource :
      (compactAtomicApprox rho n).map measurable_fst.aemeasurable =
        probabilityMixture (atomWeight tau) (atomWeight_sum tau)
          (fun i ↦ MeasureTheory.diracProba (i : X × X).1) := by
    rw [compactAtomicApprox]
    change (probabilityMixture (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ MeasureTheory.diracProba (i : X × X))).map
        measurable_fst.aemeasurable = _
    rw [probabilityMixture_map (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ MeasureTheory.diracProba (i : X × X)) measurable_fst]
    congr 1
    funext i
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (Measure.dirac (i : X × X)) = Measure.dirac (i : X × X).1
    exact Measure.map_dirac' measurable_fst (i : X × X)
  rw [hsource]
  rw [markovKernelAction_probabilityMixture_dirac]
  rfl

theorem finiteKernelRight_eq_action_map_snd
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) :
    finiteKernelRight K rho n = markovKernelAction K
      ((compactAtomicApprox rho n).map measurable_snd.aemeasurable) := by
  let tau := compactIndexLaw rho n
  have hsource :
      (compactAtomicApprox rho n).map measurable_snd.aemeasurable =
        probabilityMixture (atomWeight tau) (atomWeight_sum tau)
          (fun i ↦ MeasureTheory.diracProba (i : X × X).2) := by
    rw [compactAtomicApprox]
    change (probabilityMixture (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ MeasureTheory.diracProba (i : X × X))).map
        measurable_snd.aemeasurable = _
    rw [probabilityMixture_map (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ MeasureTheory.diracProba (i : X × X)) measurable_snd]
    congr 1
    funext i
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.snd (Measure.dirac (i : X × X)) = Measure.dirac (i : X × X).2
    exact Measure.map_dirac' measurable_snd (i : X × X)
  rw [hsource]
  rw [markovKernelAction_probabilityMixture_dirac]
  rfl

theorem jointCostSq_compactAtomicApprox
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) :
    jointCostSq (compactAtomicApprox rho n) =
      let tau := compactIndexLaw rho n
      ∑ i, (atomWeight tau i : ℝ≥0∞) *
        edist (i : X × X).1 (i : X × X).2 ^ 2 := by
  rw [compactAtomicApprox]
  exact jointCostSq_probabilityMixture_dirac
    (X := X) (ι := compactQuantizerIndex (X × X) n)
    (atomWeight (compactIndexLaw rho n))
    (atomWeight_sum (compactIndexLaw rho n)) (fun i ↦ (i : X × X))

/-- The finite-partition lift inherits the pointwise squared-cost bound. -/
theorem finiteKernelCoupling_pCost_le
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (rho : ProbabilityMeasure (X × X)) (n : ℕ) (c : ℝ≥0∞)
    (hpoint : ∀ x y,
      optimalCost 2 (LocalToGlobal.kernelPointLaw K x)
          (LocalToGlobal.kernelPointLaw K y) ≤ c * edist x y ^ 2) :
    (finiteKernelCoupling K rho n).pCost 2 ≤
      c * jointCostSq (compactAtomicApprox rho n) := by
  let tau := compactIndexLaw rho n
  rw [finiteKernelCoupling]
  change (Coupling.mixture (atomWeight tau) (atomWeight_sum tau)
      (fun i ↦ LocalToGlobal.kernelPointLaw K (i : X × X).1)
      (fun i ↦ LocalToGlobal.kernelPointLaw K (i : X × X).2)
      (fun i ↦ compactOptimalCoupling
        (LocalToGlobal.kernelPointLaw K (i : X × X).1)
        (LocalToGlobal.kernelPointLaw K (i : X × X).2))).pCost 2 ≤ _
  rw [Coupling.pCost_mixture]
  simp_rw [compactOptimalCoupling_pCost]
  rw [jointCostSq_compactAtomicApprox]
  change (∑ i, (atomWeight tau i : ℝ≥0∞) *
      optimalCost 2 (LocalToGlobal.kernelPointLaw K (i : X × X).1)
        (LocalToGlobal.kernelPointLaw K (i : X × X).2)) ≤
    c * ∑ i, (atomWeight tau i : ℝ≥0∞) *
      edist (i : X × X).1 (i : X × X).2 ^ 2
  calc
    _ ≤ ∑ i, (atomWeight tau i : ℝ≥0∞) *
        (c * edist (i : X × X).1 (i : X × X).2 ^ 2) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa [mul_comm] using
        mul_le_mul_left (hpoint (i : X × X).1 (i : X × X).2)
          (atomWeight tau i : ℝ≥0∞)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ac_rfl

theorem tendsto_finiteKernelLeft
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : Continuous (LocalToGlobal.kernelPointLaw K))
    (rho : ProbabilityMeasure (X × X)) :
    Tendsto (finiteKernelLeft K rho) atTop
      (𝓝 (markovKernelAction K (rho.map measurable_fst.aemeasurable))) := by
  have hatomic : Tendsto (compactAtomicApprox rho) atTop (𝓝 rho) :=
    tendsto_compactAtomicApprox rho
  have hmarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (compactAtomicApprox rho) rho hatomic continuous_fst
  have hout := (continuous_markovKernelAction K hK).continuousAt.tendsto.comp hmarg
  exact hout.congr' (Eventually.of_forall fun n ↦
    (finiteKernelLeft_eq_action_map_fst K rho n).symm)

theorem tendsto_finiteKernelRight
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : Continuous (LocalToGlobal.kernelPointLaw K))
    (rho : ProbabilityMeasure (X × X)) :
    Tendsto (finiteKernelRight K rho) atTop
      (𝓝 (markovKernelAction K (rho.map measurable_snd.aemeasurable))) := by
  have hatomic : Tendsto (compactAtomicApprox rho) atTop (𝓝 rho) :=
    tendsto_compactAtomicApprox rho
  have hmarg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (compactAtomicApprox rho) rho hatomic continuous_snd
  have hout := (continuous_markovKernelAction K hK).continuousAt.tendsto.comp hmarg
  exact hout.congr' (Eventually.of_forall fun n ↦
    (finiteKernelRight_eq_action_map_snd K rho n).symm)

theorem tendsto_jointCostSq_compactAtomicApprox
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (rho : ProbabilityMeasure (X × X)) :
    Tendsto (fun n ↦ jointCostSq (compactAtomicApprox rho n)) atTop
      (𝓝 (jointCostSq rho)) :=
  continuous_jointCostSq.continuousAt.tendsto.comp (tendsto_compactAtomicApprox rho)

/-- Compactness of joint laws turns the finite lifts into a coupling of the
unquantized kernel images. -/
theorem exists_kernelCoupling_pCost_le_of_joint
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : Continuous (LocalToGlobal.kernelPointLaw K))
    (rho : ProbabilityMeasure (X × X)) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hpoint : ∀ x y,
      optimalCost 2 (LocalToGlobal.kernelPointLaw K x)
          (LocalToGlobal.kernelPointLaw K y) ≤ c * edist x y ^ 2) :
    ∃ gamma : Coupling
        (markovKernelAction K (rho.map measurable_fst.aemeasurable))
        (markovKernelAction K (rho.map measurable_snd.aemeasurable)),
      gamma.pCost 2 ≤ c * jointCostSq rho := by
  let gammaSeq : ℕ → ProbabilityMeasure (Y × Y) :=
    fun n ↦ (finiteKernelCoupling K rho n).joint
  obtain ⟨gamma, phi, hphi, hgamma⟩ := CompactSpace.tendsto_subseq gammaSeq
  have hfst_gamma : Tendsto
      (fun m ↦ (gammaSeq (phi m)).map measurable_fst.aemeasurable) atTop
      (𝓝 (gamma.map measurable_fst.aemeasurable)) :=
    (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hgamma
  have hleft_sub := (tendsto_finiteKernelLeft K hK rho).comp hphi.tendsto_atTop
  have hfst_target : Tendsto
      (fun m ↦ (gammaSeq (phi m)).map measurable_fst.aemeasurable) atTop
      (𝓝 (markovKernelAction K (rho.map measurable_fst.aemeasurable))) :=
    hleft_sub.congr' (Eventually.of_forall fun m ↦
      (finiteKernelCoupling K rho (phi m)).map_fst.symm)
  have hfst : gamma.map measurable_fst.aemeasurable =
      markovKernelAction K (rho.map measurable_fst.aemeasurable) :=
    tendsto_nhds_unique hfst_gamma hfst_target
  have hsnd_gamma : Tendsto
      (fun m ↦ (gammaSeq (phi m)).map measurable_snd.aemeasurable) atTop
      (𝓝 (gamma.map measurable_snd.aemeasurable)) :=
    (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hgamma
  have hright_sub := (tendsto_finiteKernelRight K hK rho).comp hphi.tendsto_atTop
  have hsnd_target : Tendsto
      (fun m ↦ (gammaSeq (phi m)).map measurable_snd.aemeasurable) atTop
      (𝓝 (markovKernelAction K (rho.map measurable_snd.aemeasurable))) :=
    hright_sub.congr' (Eventually.of_forall fun m ↦
      (finiteKernelCoupling K rho (phi m)).map_snd.symm)
  have hsnd : gamma.map measurable_snd.aemeasurable =
      markovKernelAction K (rho.map measurable_snd.aemeasurable) :=
    tendsto_nhds_unique hsnd_gamma hsnd_target
  let Gamma : Coupling
      (markovKernelAction K (rho.map measurable_fst.aemeasurable))
      (markovKernelAction K (rho.map measurable_snd.aemeasurable)) :=
    ⟨gamma, hfst, hsnd⟩
  have hcost_gamma : Tendsto
      (fun m ↦ jointCostSq (gammaSeq (phi m))) atTop
      (𝓝 (jointCostSq gamma)) :=
    continuous_jointCostSq.continuousAt.tendsto.comp hgamma
  have hcost_source :=
    (tendsto_jointCostSq_compactAtomicApprox rho).comp hphi.tendsto_atTop
  have hcost_rhs : Tendsto
      (fun m ↦ c * jointCostSq (compactAtomicApprox rho (phi m))) atTop
      (𝓝 (c * jointCostSq rho)) :=
    (ENNReal.continuous_const_mul hc).continuousAt.tendsto.comp hcost_source
  have hcost_le : ∀ᶠ m in atTop,
      jointCostSq (gammaSeq (phi m)) ≤
        c * jointCostSq (compactAtomicApprox rho (phi m)) := by
    filter_upwards with m
    change jointCostSq (finiteKernelCoupling K rho (phi m)).joint ≤ _
    rw [jointCostSq_eq_pCost]
    exact finiteKernelCoupling_pCost_le K rho (phi m) c hpoint
  have hlimit_le : jointCostSq gamma ≤ c * jointCostSq rho :=
    le_of_tendsto_of_tendsto hcost_gamma hcost_rhs hcost_le
  refine ⟨Gamma, ?_⟩
  rw [← jointCostSq_eq_pCost Gamma]
  exact hlimit_le

set_option maxHeartbeats 400000 in
/-- Finite-partition lifting of a point-law squared transport contraction to
arbitrary input laws. -/
theorem optimalCost_markovKernelAction_le
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : Continuous (LocalToGlobal.kernelPointLaw K))
    (c : ℝ≥0∞) (hc : c ≠ ∞)
    (hpoint : ∀ x y,
      optimalCost 2 (LocalToGlobal.kernelPointLaw K x)
          (LocalToGlobal.kernelPointLaw K y) ≤ c * edist x y ^ 2)
    (mu nu : ProbabilityMeasure X) :
    optimalCost 2 (markovKernelAction K mu) (markovKernelAction K nu) ≤
      c * optimalCost 2 mu nu := by
  let pi : Coupling mu nu := compactOptimalCoupling mu nu
  obtain ⟨gamma, hgamma⟩ :=
    exists_kernelCoupling_pCost_le_of_joint K hK pi.joint c hc hpoint
  have hmu := congrArg (markovKernelAction K) pi.map_fst
  have hnu := congrArg (markovKernelAction K) pi.map_snd
  calc
    optimalCost 2 (markovKernelAction K mu) (markovKernelAction K nu) =
        optimalCost 2
          (markovKernelAction K (pi.joint.map measurable_fst.aemeasurable))
          (markovKernelAction K (pi.joint.map measurable_snd.aemeasurable)) :=
      congrArg₂ (optimalCost 2) hmu.symm hnu.symm
    _ ≤ gamma.pCost 2 := optimalCost_le_pCost 2 gamma
    _ ≤ c * jointCostSq pi.joint := hgamma
    _ = c * pi.pCost 2 := by rw [jointCostSq_eq_pCost]
    _ = c * optimalCost 2 mu nu := by
      simpa only [pi] using congrArg (fun a : ℝ≥0∞ ↦ c * a)
        (compactOptimalCoupling_pCost mu nu)

theorem wasserstein_two_pow_two
    {X : Type u} [PseudoEMetricSpace X] [MeasurableSpace X]
    (mu nu : ProbabilityMeasure X) :
    wasserstein 2 mu nu ^ 2 = optimalCost 2 mu nu := by
  rw [wasserstein, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A weakly continuous Markov kernel on a compact metric standard-Borel
space contracts all input laws whenever it contracts every pair of point
laws.  The metric may in particular be an intrinsic component metric. -/
theorem wasserstein_markovKernelAction_le
    {X : Type u} [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {Y : Type v} [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (hK : Continuous (LocalToGlobal.kernelPointLaw K))
    (r : ℝ≥0)
    (hpoint : ∀ x y,
      wasserstein 2 (LocalToGlobal.kernelPointLaw K x)
          (LocalToGlobal.kernelPointLaw K y) ≤ (r : ℝ≥0∞) * edist x y)
    (mu nu : ProbabilityMeasure X) :
    wasserstein 2 (markovKernelAction K mu) (markovKernelAction K nu) ≤
      (r : ℝ≥0∞) * wasserstein 2 mu nu := by
  have hpoint_cost (x y : X) :
      optimalCost 2 (LocalToGlobal.kernelPointLaw K x)
          (LocalToGlobal.kernelPointLaw K y) ≤
        (r : ℝ≥0∞) ^ 2 * edist x y ^ 2 := by
    calc
      optimalCost 2 (LocalToGlobal.kernelPointLaw K x)
          (LocalToGlobal.kernelPointLaw K y) =
          wasserstein 2 (LocalToGlobal.kernelPointLaw K x)
            (LocalToGlobal.kernelPointLaw K y) ^ 2 :=
        (wasserstein_two_pow_two _ _).symm
      _ ≤ ((r : ℝ≥0∞) * edist x y) ^ 2 :=
        pow_le_pow_left' (hpoint x y) 2
      _ = (r : ℝ≥0∞) ^ 2 * edist x y ^ 2 := mul_pow _ _ 2
  have hcost := optimalCost_markovKernelAction_le K hK
    ((r : ℝ≥0∞) ^ 2) (by simp) hpoint_cost mu nu
  apply (ENNReal.pow_le_pow_left_iff (by norm_num : (2 : ℕ) ≠ 0)).mp
  rw [wasserstein_two_pow_two]
  rw [mul_pow, wasserstein_two_pow_two]
  exact hcost

end
end RotationMixing

module

public import HarmonicMeasure.BrownianCoarseOscillation

@[expose] public section


/-! A coarse landing before the source hit is contained in the literal path
oscillation error. The delta is chosen before all later compact targets. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess

def coarseLandingBeforeSourceEvent (d : ℕ) (E F K C : Set (Ambient d)) :
    Set (ContinuousPath (Ambient d)) :=
  Heat.brownianHitEvent d Eᶜ F∩
    ({ω | ContinuousPath.exitTime Kᶜ ω ≤ ContinuousPath.exitTime Eᶜ ω}∩
      Heat.brownianHitEvent d Kᶜ C)

theorem measurableSet_coarseLandingBeforeSourceEvent (d : ℕ)
    (E F K C : Set (Ambient d)) (hE : IsClosed E) (hF : MeasurableSet F)
    (hK : IsClosed K) (hC : MeasurableSet C) :
    MeasurableSet (coarseLandingBeforeSourceEvent d E F K C) :=
  (Heat.measurableSet_brownianHitEvent d Eᶜ hE.isOpen_compl F hF).inter
    ((measurableSet_le (ContinuousPath.measurable_exitTime Kᶜ hK.isOpen_compl)
      (ContinuousPath.measurable_exitTime Eᶜ hE.isOpen_compl)).inter
      (Heat.measurableSet_brownianHitEvent d Kᶜ hK.isOpen_compl C hC))

theorem coarseLandingBeforeSourceEvent_subset_oscillation (d : ℕ)
    (E F K C : Set (Ambient d)) (k δ : ℝ) (hδ : 0 < δ) (hkδ : 4*k ≤ δ)
    (hClose : K⊆Metric.cthickening k E)
    (hFar : ∀ z∈C,∀ y∈F,δ-k ≤ dist z y) :
    coarseLandingBeforeSourceEvent d E F K C⊆hitIntervalOscillationEvent E k (δ/2) := by
  intro ω hω
  obtain ⟨hF,hOrder,hC⟩ := hω
  change ContinuousPath.exitTime Eᶜ ω < ⊤ ∧
    ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)∈F at hF
  change ContinuousPath.exitTime Kᶜ ω < ⊤ ∧
    ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈C at hC
  change ContinuousPath.exitTime Kᶜ ω ≤ ContinuousPath.exitTime Eᶜ ω at hOrder
  have hτ := path_exitTime_mono (compl_subset_compl.mpr hClose) ω
  have hτfin : ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω≠⊤ :=
    ne_top_of_le_ne_top hC.1.ne hτ
  have hLo : (ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω).toNNReal ≤
      (ContinuousPath.exitTime Kᶜ ω).toNNReal := by
    apply ENNReal.coe_le_coe.mp
    simpa only [ENNReal.coe_toNNReal hτfin,ENNReal.coe_toNNReal hC.1.ne] using hτ
  have hHi : (ContinuousPath.exitTime Kᶜ ω).toNNReal ≤
      (ContinuousPath.exitTime Eᶜ ω).toNNReal := by
    apply ENNReal.coe_le_coe.mp
    simpa only [ENNReal.coe_toNNReal hC.1.ne,ENNReal.coe_toNNReal hF.1.ne] using hOrder
  have hDist := hFar _ hC.2 _ hF.2
  refine ⟨hF.1,(ContinuousPath.exitTime Kᶜ ω).toNNReal,⟨hLo,hHi⟩,?_⟩
  linarith only [hδ,hkδ,hDist]

theorem exists_brownian_delta_controlling_coarse_targets
    (d : ℕ) (hd : 1 ≤ d) (E : Set (Ambient d)) (hE : IsClosed E) (F : Set (Ambient d)) :
    let ν := Heat.brownianPathLaw d (translatedUniformSphereMeasure d hd 0 2)
    ∃ δ : ℕ → ℝ,(∀ n,0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => (coarseMesh n : ℝ)/δ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,4*(coarseMesh n : ℝ) ≤ δ n) ∧
      ∀ K C : ℕ → Set (Ambient d),
        (∀ᶠ n in atTop,K n⊆Metric.cthickening (coarseMesh n : ℝ) E) →
        (∀ᶠ n in atTop,∀ z∈C n,∀ y∈F,δ n-(coarseMesh n : ℝ) ≤ dist z y) →
        Tendsto (fun n => ν (coarseLandingBeforeSourceEvent d E F (K n) (C n))) atTop (𝓝 0) := by
  intro ν
  obtain ⟨δ,hpos,hm,hzero,hratio,hmesh,herr,_hFErr⟩ :=
    exists_brownian_coarse_oscillation_delta d hd E hE F
  refine ⟨δ,hpos,hm,hzero,hratio,hmesh,?_⟩
  intro K C hClose hFar
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [hmesh,hClose,hFar] with n hn hcn hfn
  exact measure_mono (coarseLandingBeforeSourceEvent_subset_oscillation
    d E F (K n) (C n) (coarseMesh n : ℝ) (δ n) (hpos n) hn hcn hfn)

end HarmonicMeasure.Approximation

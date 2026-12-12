module

public import BrownianHitShift
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Actual Brownian restart transports volume-almost-everywhere null hitting
probabilities to every point of an open region. The proof uses the pinned
deterministic Markov property, the proved Gaussian transition density, and
a countable family of positive times tending to zero. No harmonicity or
strong-maximum-principle property of hitting probabilities is assumed.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem brownian_shift_event_null_of_ae_volume_null (d : ℕ)
    (D : Set (MarkovProcess.ContinuousPath (Ambient d))) (hD : MeasurableSet D)
    (hnull : ∀ᵐ y : Ambient d ∂volume, MarkovProcess.brownianMotionE y D = 0)
    {t : ℝ≥0} (ht : 0 < t) (x : Ambient d) :
    MarkovProcess.brownianMotionE x (shift t ⁻¹' D) = 0 := by
  let Q : Kernel (Ambient d) (MarkovProcess.ContinuousPath (Ambient d)) :=
    MarkovProcess.SubMarkovKernelSemigroup.IsConservative.continuousProcess
    MarkovProcess.heatSemigroupE MarkovProcess.isConservative_heatSemigroupE
  have hmap := (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d)).continuousProcess_map_shift
    MarkovProcess.heatSemigroupE MarkovProcess.isConservative_heatSemigroupE
    MarkovProcess.kolmogorovRegular_heatSemigroupE t
  have hh := congrArg (fun κ : Kernel (Ambient d) (MarkovProcess.ContinuousPath (Ambient d)) => κ x D) hmap
  rw [Kernel.map_apply _ (measurable_shift_fixed t), Measure.map_apply (measurable_shift_fixed t) hD,
    Kernel.comp_apply, Measure.bind_apply hD Q.aemeasurable] at hh
  have hac : MarkovProcess.heatSemigroupE t x ≪ (volume : Measure (Ambient d)) := by
    rw [MarkovProcess.heatSemigroupE_apply, heatMeasure_eq_withDensity_kernel d ht x]
    exact withDensity_absolutelyContinuous _ _
  have hz : ∀ᵐ y ∂MarkovProcess.heatSemigroupE t x, Q y D = 0 := hac.ae_eq hnull
  change MarkovProcess.brownianMotionE x (shift t ⁻¹' D) = _ at hh
  rw [hh]
  calc
    _ = ∫⁻ _y, (0 : ℝ≥0∞) ∂MarkovProcess.heatSemigroupE t x := lintegral_congr_ae hz
    _ = 0 := lintegral_zero

theorem exitTime_mono_set (d : ℕ) {V U : Set (Ambient d)} (hsub : V ⊆ U)
    (omega : MarkovProcess.ContinuousPath (Ambient d)) : exitTime V omega ≤ exitTime U omega := by
  apply (le_exitTime_iff U omega _).mpr
  intro t ht
  exact exitTime_le_of_notMem V omega t (fun hV => ht (hsub hV))

def brownianSmallTime (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

theorem brownianSmallTime_pos (n : ℕ) : 0 < brownianSmallTime n := by
  unfold brownianSmallTime
  positivity

theorem brownianSmallTime_tendsto_zero :
    Tendsto (fun n => (brownianSmallTime n : ℝ≥0∞)) atTop (𝓝 0) := by
  have h := (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  exact h

theorem brownianExitLaw_null_of_ae_volume_null_on_open (d : ℕ)
    (U : Set (Ambient d)) (hU : IsOpen U) (V : Set (Ambient d)) (hV : IsOpen V)
    (hsub : V ⊆ U) (B : Set (Ambient d)) (hB : MeasurableSet B)
    (hnull : ∀ᵐ y : Ambient d ∂volume, y ∈ V → brownianExitLaw d U hU y B = 0)
    (x : Ambient d) (hx : x ∈ V) : brownianExitLaw d U hU x B = 0 := by
  let H := brownianHitEvent d U B
  let D : Set (MarkovProcess.ContinuousPath (Ambient d)) := H ∩ {omega | omega 0 ∈ V}
  have hH : MeasurableSet H := measurableSet_brownianHitEvent d U hU B hB
  have hD : MeasurableSet D := hH.inter (measurable_coordinateProcess 0 hV.measurableSet)
  have hDzero : ∀ᵐ y : Ambient d ∂volume, MarkovProcess.brownianMotionE y D = 0 := by
    filter_upwards [hnull] with y hy
    by_cases hyV : y ∈ V
    · apply measure_mono_null inter_subset_left
      exact (brownianExitLaw_apply_hitEvent d U hU y B hB).symm.trans (hy hyV)
    · have hzero := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
        MarkovProcess.isConservative_heatSemigroupE MarkovProcess.kolmogorovRegular_heatSemigroupE y
      apply measure_mono_null (t := {omega | omega 0 ≠ y}) ?_ (ae_iff.mp hzero)
      intro omega homega heq
      exact hyV (heq ▸ homega.2)
  have havoid (n : ℕ) : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x,
      omega ∉ shift (brownianSmallTime n) ⁻¹' D := by
    apply ae_iff.mpr
    simpa only [not_not, Set.ofPred_mem_eq] using
      brownian_shift_event_null_of_ae_volume_null d D hD hDzero (brownianSmallTime_pos n) x
  have h0 := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
    MarkovProcess.isConservative_heatSemigroupE MarkovProcess.kolmogorovRegular_heatSemigroupE x
  have havoidAll : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x, ∀ n : ℕ,
      omega ∉ shift (brownianSmallTime n) ⁻¹' D := ae_all_iff.mpr havoid
  have hAE : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x, omega ∉ H := by
    filter_upwards [h0, havoidAll] with omega homega hnot
    intro hhit
    have hpos := exitTime_pos_of_mem_open d V hV omega (homega ▸ hx)
    have hevent : ∀ᶠ n : ℕ in atTop, (brownianSmallTime n : ℝ≥0∞) < exitTime V omega :=
      brownianSmallTime_tendsto_zero.eventually (Iio_mem_nhds hpos)
    obtain ⟨n, hn⟩ := hevent.exists
    have hUtime := hn.trans_le (exitTime_mono_set d hsub omega)
    have hshift := (brownianHitEvent_shift_iff d U B omega (brownianSmallTime n) hUtime).mpr hhit
    have hstart : shift (brownianSmallTime n) omega 0 ∈ V := by
      simpa only [shift_apply, add_zero] using mem_of_lt_exitTime V omega (brownianSmallTime n) hn
    exact hnot n ⟨hshift, hstart⟩
  rw [brownianExitLaw_apply_hitEvent d U hU x B hB]
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hAE


end HarmonicMeasure.Heat

module

public import HarmonicMeasure.NeighbourhoodOscillation
public import HarmonicMeasure.SlowScales
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section


/-! A genuine decreasing Brownian oscillation scale is chosen from the
original path law before any new contraction system. It satisfies both
the manuscript's k=o(delta) and its delta/2 exceptional-event estimate. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem neighbourhoodOscillationEvent_antitone
    (E : Set X) (k : ℝ) : Antitone (neighbourhoodOscillationEvent E k) := by
  intro a b hab ω hω
  refine ⟨hω.1,?_⟩
  obtain ⟨q,hq⟩ := mem_iUnion.mp hω.2
  exact mem_iUnion.mpr ⟨q,hq.1,hab.trans_lt hq.2⟩

theorem exists_monotone_oscillation_delta
    (ν : Measure (ContinuousPath X)) [IsFiniteMeasure ν]
    (E : Set X) (hE : IsClosed E) (k : ℕ → NNReal)
    (hkm : Antitone k) (hk : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ,(∀ n,0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => (k n : ℝ)/δ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,4*(k n : ℝ) ≤ δ n) ∧
      Tendsto (fun n => ν (neighbourhoodOscillationEvent E (k n : ℝ) (δ n/2)))
        atTop (𝓝 0) := by
  have hThreshold (m : ℕ) : ∃ N : ℕ,∀ n≥N,
      ν (neighbourhoodOscillationEvent E (k n : ℝ) (1/((m : ℝ)+1))) ≤
        ENNReal.ofReal (1/((m : ℝ)+1)) := by
    have heps : (0 : ℝ) < 1/((m : ℝ)+1) := by positivity
    have hlim := measure_neighbourhoodOscillationEvent_tendsto_zero ν E hE
      (fun n => (k n : ℝ)) hk _ heps
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr heps)))
    exact ⟨N,fun n hn => (hN n hn).le⟩
  choose N hN using hThreshold
  let j := slowIndex N
  let e : ℕ → ℝ := fun n => 1/((j n : ℝ)+1)
  have hepos (n : ℕ) : 0 < e n := by dsimp only [e];positivity
  have hj : Tendsto (fun n => (j n : ℝ)+1) atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [(tendsto_natCast_atTop_atTop.comp (slowIndex_tendsto N)).eventually
      (eventually_ge_atTop R)] with n hn
    dsimp only [j]
    change R ≤ (slowIndex N n : ℝ) at hn
    linarith only [hn]
  have he : Tendsto e atTop (𝓝 0) := hj.const_div_atTop 1
  have hem : Antitone e := by
    intro n m hnm
    apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (j n : ℝ)+1)
    exact_mod_cast Nat.add_le_add_right (slowIndex_monotone N hnm) 1
  let δ : ℕ → ℝ := fun n => max (4*Real.sqrt (k n : ℝ)) (2*e n)
  have hδpos (n : ℕ) : 0 < δ n := (mul_pos (by norm_num) (hepos n)).trans_le (le_max_right _ _)
  have hδm : Antitone δ := by
    intro n m hnm
    exact max_le_max
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hkm hnm)) (by norm_num))
      (mul_le_mul_of_nonneg_left (hem hnm) (by norm_num))
  have hroot : Tendsto (fun n => Real.sqrt (k n : ℝ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hk
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero,max_self] using (hroot.const_mul 4).max (he.const_mul 2)
  have hRatioBound (n : ℕ) : (k n : ℝ)/δ n ≤ Real.sqrt (k n : ℝ)/4 := by
    apply (div_le_iff₀ (hδpos n)).mpr
    have hMax : 4*Real.sqrt (k n : ℝ) ≤ δ n := le_max_left _ _
    have hp := mul_le_mul_of_nonneg_left hMax (Real.sqrt_nonneg (k n : ℝ))
    have hs := Real.sq_sqrt (k n).coe_nonneg
    nlinarith only [hp,hs]
  have hRatio : Tendsto (fun n => (k n : ℝ)/δ n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun n => Real.sqrt (k n : ℝ)/4) atTop (𝓝 0) from by
        simpa only [zero_div] using hroot.div_const 4)
      (Eventually.of_forall (fun n => div_nonneg (k n).coe_nonneg (hδpos n).le))
      (Eventually.of_forall hRatioBound)
  have hMesh : ∀ᶠ n in atTop,4*(k n : ℝ) ≤ δ n := by
    filter_upwards [hRatio.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with n hn
    have hb := (div_lt_iff₀ (hδpos n)).mp hn
    linarith only [hb]
  have hErr : Tendsto (fun n => ν (neighbourhoodOscillationEvent E (k n : ℝ) (δ n/2)))
      atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n => ENNReal.ofReal (e n)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun _ => bot_le))
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have hchoice := hN (j n) n (slowIndex_threshold N n hn)
    have hDelta : e n ≤ δ n/2 := by
      have hm : 2*e n ≤ δ n := le_max_right _ _
      linarith only [hm]
    exact (measure_mono (neighbourhoodOscillationEvent_antitone E (k n : ℝ) hDelta)).trans hchoice
  exact ⟨δ,hδpos,hδm,hδ,hRatio,hMesh,hErr⟩

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.MeasureLocalDimension
public import LogarithmicRates
public import FilterFatouBounds
public import Mathlib.MeasureTheory.Function.EssSup

@[expose] public section


/-! Literal nonnegative extended lower logarithmic dimension at all radii.
Positive finite ball masses are explicit in logarithmic conversions. The
ofReal truncation only removes negative finite ratios; at small positive
radii its lower limit is the usual nonnegative local dimension. -/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.Heat HarmonicMeasure.Analytic
open scoped Topology ENNReal NNReal
namespace HarmonicMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

def lowerLocalDimension (μ : Measure X) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ => ENNReal.ofReal (localLogRatio μ x r)) (𝓝[>] (0 : ℝ))

theorem lowerLocalDimension_ge_of_small_ball_growth (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (hPos : ∀ r : ℝ,0<r → 0<μ (ball x r)) {s C R : ℝ}
    (hC : 0<C) (hR : 0<R)
    (hGrowth : ∀ r : ℝ,0<r → r<R → μ (ball x r)≤ENNReal.ofReal (C*r^s)) :
    ENNReal.ofReal s≤lowerLocalDimension μ x := by
  apply ofReal_le_liminf_of_eventually_lower
  intro ε hε
  have hErr : Tendsto (fun r : ℝ => Real.log C/logScale r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    logScale_tendsto.const_div_atTop (Real.log C)
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),0<r ∧ r<1 ∧ r<R :=
    (show ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),0<r from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds).and
        ((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds))
  filter_upwards [hSmall,hErr.eventually (gt_mem_nhds hε)] with r hr hE
  have hMass : 0<(μ (ball x r)).toReal := ENNReal.toReal_pos (hPos r hr.1).ne' (measure_ne_top μ _)
  have hBound : (μ (ball x r)).toReal≤C*r^s := by
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hGrowth r hr.1 hr.2.2)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hr.1.le s))] using hb
  have hLog := negativeLog_div_logScale_lower hr.1 hr.2.1 hMass hC hBound
  have hRatio : (-Real.log (μ (ball x r)).toReal)/logScale r=localLogRatio μ x r := by
    rw [logScale_eq_neg_log,neg_div_neg_eq]
    rfl
  rw [hRatio] at hLog
  exact ENNReal.ofReal_le_ofReal (by linarith only [hLog,hE])

theorem radiusGrowthSet_le_lowerLocalDimension (μ : Measure X) [IsFiniteMeasure μ]
    (t : ℝ≥0) (j : ℕ) (x : X) (hx : x∈radiusGrowthSet μ t j)
    (hPos : ∀ r : ℝ,0<r → 0<μ (ball x r)) :
    (t : ℝ≥0∞)≤lowerLocalDimension μ x := by
  have hGrowth : ∀ r : ℝ,0<r → r<smallRadius j →
      μ (ball x r)≤ENNReal.ofReal ((2 : ℝ)^(t : ℝ)*r^(t : ℝ)) := by
    intro r hr hrR
    have hb := radiusGrowthSet_ball_growth μ t j x hx r hr hrR
    simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ)≤2) (t : ℝ)),
      ←ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ)<2),←ENNReal.ofReal_rpow_of_pos hr,ENNReal.ofReal_ofNat] using hb
  have h := lowerLocalDimension_ge_of_small_ball_growth μ x hPos
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) (t : ℝ)) (smallRadius_pos j) hGrowth
  simpa only [ENNReal.ofReal_coe_nnreal] using h

theorem mem_some_radiusGrowthSet_of_lt_lowerLocalDimension
    (μ : Measure X) [IsFiniteMeasure μ] (x : X) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞)<lowerLocalDimension μ x) :
    x∈⋃ j : ℕ,radiusGrowthSet μ t j := by
  have hLocal : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      (t : ℝ≥0∞)<ENNReal.ofReal (localLogRatio μ x r) := eventually_lt_of_lt_liminf ht
  have hGrowth : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      μ (ball x r)≤(ENNReal.ofReal r)^(t : ℝ) := by
    have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),r<1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hLocal,self_mem_nhdsWithin,hSmall] with r hL hr hr1
    have hRatioPos : 0<localLogRatio μ x r := ENNReal.ofReal_pos.mp ((show (0 : ℝ≥0∞)≤(t : ℝ≥0∞) from bot_le).trans_lt hL)
    have hReal := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top ENNReal.ofReal_ne_top).mpr hL
    simp only [ENNReal.coe_toReal,ENNReal.toReal_ofReal hRatioPos.le] at hReal
    exact measure_le_power_of_logRatio_gt (measure_ne_top μ _) hr hr1 hReal
  obtain ⟨j,hj⟩ := eventually_atTop.mp (smallRadius_tendsto_zeroWithin.eventually hGrowth)
  refine mem_iUnion.mpr ⟨j,mem_iInter.mpr fun n => mem_iInter.mpr fun hn => ?_⟩
  exact hj n hn

end HarmonicMeasure

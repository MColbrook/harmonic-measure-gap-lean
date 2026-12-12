module

public import DyadicWitnessScales
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Literal coarse sqrt(stage) and slowly growing enlargement errors after
normalization by stage*log2. The exact source logarithmic factors remain. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem dyadic_coarse_relative_tendsto_zero {α : Type*} (F : Filter α)
    (stage : α → ℝ) (hStage : Tendsto stage F atTop) :
    Tendsto (fun n => (Real.sqrt (stage n)*Real.log 2)/(stage n*Real.log 2)) F (𝓝 0) := by
  have hInv : Tendsto (fun n => (Real.sqrt (stage n))⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hStage)
  apply hInv.congr'
  filter_upwards [hStage.eventually (eventually_ge_atTop 1)] with n hn
  have hs : 0 < stage n := zero_lt_one.trans_le hn
  have hSqrt : 0 < Real.sqrt (stage n) := Real.sqrt_pos.mpr hs
  have hLog : Real.log 2≠0 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne'
  have hSq := Real.sq_sqrt hs.le
  field_simp [hs.ne',hSqrt.ne',hLog]
  nlinarith only [hSq]

theorem dyadic_enlargement_relative_tendsto_zero {α : Type*} (F : Filter α)
    (stage L : α → ℝ)
    (hSlow : Tendsto (fun n => Real.log (L n)/stage n) F (𝓝 0)) :
    Tendsto (fun n => Real.log (L n)/(stage n*Real.log 2)) F (𝓝 0) := by
  have h := hSlow.div_const (Real.log 2)
  simpa only [zero_div,div_div] using h

end HarmonicMeasure.WitnessEntropy

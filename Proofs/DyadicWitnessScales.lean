module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section


/-! Literal dyadic band scales for Section7's finite witness record.
All logarithms remain natural; the exact factor log2 is retained. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem dyadic_negative_log (level : ℝ) :
    -Real.log ((2 : ℝ)^(-level))=level*Real.log 2 := by
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2)]
  ring

theorem log_scale_bandwidth_of_ratio (mesh scale width : ℝ)
    (hMesh : 0 < mesh) (hScale : 0 < scale) (hRatio : scale/mesh ≤ (2 : ℝ)^width) :
    -Real.log mesh-width*Real.log 2 ≤ -Real.log scale := by
  have h := Real.log_le_log (div_pos hScale hMesh) hRatio
  rw [Real.log_div hScale.ne' hMesh.ne',Real.log_rpow (by norm_num : (0 : ℝ)<2)] at h
  linarith

theorem dyadic_fine_log_bounds (level n C0 : ℝ) (hLow : n ≤ level) (hHigh : level ≤ C0*n) :
    n*Real.log 2 ≤ -Real.log ((2 : ℝ)^(-level)) ∧
      -Real.log ((2 : ℝ)^(-level)) ≤ C0*(n*Real.log 2) := by
  rw [dyadic_negative_log]
  have hLog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  constructor
  · exact mul_le_mul_of_nonneg_right hLow hLog
  · have h := mul_le_mul_of_nonneg_right hHigh hLog
    nlinarith only [h]

theorem dyadic_coarse_log (stage : ℝ) :
    -Real.log ((2 : ℝ)^(-Real.sqrt stage))=Real.sqrt stage*Real.log 2 :=
  dyadic_negative_log _

end HarmonicMeasure.WitnessEntropy

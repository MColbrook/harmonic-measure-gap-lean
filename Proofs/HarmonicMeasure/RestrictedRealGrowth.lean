module

public import HarmonicMeasure.SourceGrowthData

@[expose] public section


/-! The original restricted probability has a genuine all-centres all-radii
real ball-growth bound from the exact conditional source. The measures are
kept distinct and the factor mu(F) is restored before comparison. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ProbabilityTheory
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem original_restricted_real_ball_growth_of_cond_growth
    (μ : Measure X) [IsProbabilityMeasure μ]
    (F : Set X) (hF : MeasurableSet F) (hFmass : μ F≠0)
    (C s : ℝ) (hC : 0 < C)
    (hGrowth : ∀ x r,0 < r → ProbabilityTheory.cond μ F (Metric.ball x r)≤ENNReal.ofReal (C*r^s)) :
    ∀ x r,0 < r → μ.real (F∩Metric.ball x r)≤C*r^s := by
  letI : IsProbabilityMeasure (ProbabilityTheory.cond μ F) := source_cond_isProbabilityMeasure μ F hFmass
  intro x r hr
  have hIdentity : μ (F∩Metric.ball x r)=μ F*ProbabilityTheory.cond μ F (Metric.ball x r) := by
    rw [ProbabilityTheory.cond_apply hF,←mul_assoc,
      ENNReal.mul_inv_cancel hFmass (measure_ne_top μ F),one_mul]
  have hMass : μ F≤1 := (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := μ))
  have hBound : μ (F∩Metric.ball x r)≤ProbabilityTheory.cond μ F (Metric.ball x r) := by
    rw [hIdentity]
    simpa only [one_mul] using mul_le_mul' hMass (le_rfl : ProbabilityTheory.cond μ F (Metric.ball x r)≤_)
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hBound.trans (hGrowth x r hr))
  simpa only [Measure.real,ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hr.le s))] using hReal

end HarmonicMeasure.Approximation

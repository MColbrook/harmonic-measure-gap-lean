module

public import HarmonicMeasureAnalytic.Brownian
public import Mathlib.Tactic.Convert

/-! Elementary comparisons between genuine Brownian transition and exit laws. -/

@[expose] public section

noncomputable section
open Set MeasureTheory MarkovProcess
open scoped ENNReal NNReal

namespace HarmonicMeasure.Analytic

/-- Being outside the domain at a fixed time forces a finite first exit. -/
theorem heatMeasure_outside_le_exit_mass {d : ℕ} (U : Set (Euclidean d))
    (hU : IsOpen U) (x : Euclidean d) (t : ℝ≥0) :
    MarkovProcess.heatMeasure x t Uᶜ ≤ harmonicMeasure U hU x univ := by
  rw [harmonicMeasure_univ]
  unfold brownianLaw
  have hmeas : Measurable (fun ω : Path d => ω t) := by
    convert! (MarkovProcess.ContinuousPath.measurable_coordinateProcess (alpha := Euclidean d) t)
  rw [← MarkovProcess.brownianMotionE_map_eval t x,
    Measure.map_apply hmeas hU.measurableSet.compl]
  apply measure_mono
  intro ω hω
  exact (MarkovProcess.ContinuousPath.exitTime_le_of_notMem U ω t hω).trans_lt (by simp)

/-- A positive Gaussian transition mass outside implies a nonzero exit law. -/
theorem harmonicMeasure_ne_zero_of_heatMeasure_outside {d : ℕ}
    (U : Set (Euclidean d)) (hU : IsOpen U) (x : Euclidean d) (t : ℝ≥0)
    (hout : 0 < MarkovProcess.heatMeasure x t Uᶜ) : harmonicMeasure U hU x ≠ 0 := by
  intro hzero
  have h : MarkovProcess.heatMeasure x t Uᶜ ≤ 0 := by
    simpa only [hzero, Measure.coe_zero, Pi.zero_apply] using
      (heatMeasure_outside_le_exit_mass U hU x t)
  exact (not_lt_of_ge h) hout


end HarmonicMeasure.Analytic

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section


/-! The manuscript's actual open-ball growth bound supplies the closed-ball
version used in the dyadic energy proofs, with explicit factor 2^s. The
unspecified fixed growth constant is changed, not the exponent or domain. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

 theorem closedBall_growth_of_openBall_growth (μ : Measure X) (C s : ℝ)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s)) :
    ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal ((C*(2 : ℝ)^s)*r^s) := by
  intro x r hr
  calc
    _ ≤ μ (Metric.ball x (2*r)) := measure_mono (Metric.closedBall_subset_ball (by linarith))
    _ ≤ ENNReal.ofReal (C*(2*r)^s) := hg x (2*r) (mul_pos (by norm_num) hr)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ)≤2) hr.le]
      congr 1
      ring

end HarmonicMeasure.Potential

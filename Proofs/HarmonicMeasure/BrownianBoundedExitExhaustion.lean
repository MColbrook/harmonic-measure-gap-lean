module

public import HarmonicMeasure.PathExitEvents
public import BrownianPotentialExcessive
public import Mathlib.Topology.Connected.LocallyConnected

@[expose] public section


/-! Actual Brownian exit-law exhaustion into the original complement.
The bounded domains are intersected with genuine expanding balls and then
replaced by the connected component of the original pole. Infinite original
exits contribute no mass to those complement events. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownianExitLaw_apply_pathExitEvent (d : ℕ) (U : Set (Ambient d))
    (hU : IsOpen U) (x : Ambient d) (A : Set (Ambient d)) (hA : MeasurableSet A) :
    brownianExitLaw d U hU x A=brownianMotionE x (pathExitEvent U A) := by
  rw [brownianExitLaw,SubMarkovKernelSemigroup.IsConservative.exitLaw_apply _ _ _ _ hA]
  rfl

theorem brownianExitLaw_connectedComponent_eq (d : ℕ) (U : Set (Ambient d))
    (hU : IsOpen U) (x : Ambient d) :
    brownianExitLaw d (connectedComponentIn U x) hU.connectedComponentIn x=
      brownianExitLaw d U hU x := by
  have h0 : ∀ᵐ ω ∂brownianMotionE x,ω 0=x :=
    SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
      isConservative_heatSemigroupE kolmogorovRegular_heatSemigroupE x
  apply Measure.ext
  intro A hA
  rw [brownianExitLaw_apply_pathExitEvent d _ _ x A hA,
    brownianExitLaw_apply_pathExitEvent d _ _ x A hA]
  apply measure_congr
  filter_upwards [h0] with ω hω
  have heq : ContinuousPath.exitTime (connectedComponentIn U x) ω=ContinuousPath.exitTime U ω := by
    rw [←hω]
    exact exitTime_connectedComponentIn_eq U ω
  simp only [pathExitEvent,mem_ofPred_eq,heq]

theorem brownian_bounded_component_exit_limit (d : ℕ) (U : Set (Ambient d))
    (hU : IsOpen U) (x : Ambient d) (A : Set (Ambient d))
    (hA : MeasurableSet A) (hOutside : A⊆Uᶜ) :
    Tendsto (fun n : ℕ => brownianExitLaw d
      (connectedComponentIn (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) x)
      ((hU.inter Metric.isOpen_ball).connectedComponentIn) x A) atTop
      (𝓝 (brownianExitLaw d U hU x A)) := by
  have heq : (fun n : ℕ => brownianExitLaw d
      (connectedComponentIn (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) x)
      ((hU.inter Metric.isOpen_ball).connectedComponentIn) x A)=
      (fun n : ℕ => brownianMotionE x (pathExitEvent (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) A)) := by
    funext n
    rw [brownianExitLaw_connectedComponent_eq d
      (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) (hU.inter Metric.isOpen_ball) x,
      brownianExitLaw_apply_pathExitEvent d
        (U∩Metric.ball (0 : Ambient d) ((n : ℝ)+1)) (hU.inter Metric.isOpen_ball) x A hA]
  rw [heq,brownianExitLaw_apply_pathExitEvent d U hU x A hA]
  simpa only [Function.comp_def,iUnion_pathExitEvent_expanding_ball U A hOutside] using
    (tendsto_measure_iUnion_atTop (μ := brownianMotionE x)
      (pathExitEvent_expanding_ball_monotone U A hOutside))

end HarmonicMeasure.Heat

module

public import HarmonicMeasure.PathBoundedExhaustion
public import MarkovProcess.Trajectory.ExitLaw
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section


/-! Literal finite-exit events into the original domain's complement.
Their monotone union under expanding bounded domains is proved pathwise,
including paths with infinite original exit time. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess

def pathExitEvent {X : Type*} [PseudoMetricSpace X] (U A : Set X) : Set (ContinuousPath X) :=
  {ω | ContinuousPath.exitTime U ω < ⊤ ∧ ω ((ContinuousPath.exitTime U ω).toNNReal)∈A}

theorem path_exitTime_eq_of_subset_exit_not_mem {X : Type*} [PseudoMetricSpace X]
    {U V : Set X} (hUV : U⊆V) (ω : ContinuousPath X)
    (hfinite : ContinuousPath.exitTime U ω < ⊤)
    (hout : ω ((ContinuousPath.exitTime U ω).toNNReal)∉V) :
    ContinuousPath.exitTime U ω=ContinuousPath.exitTime V ω := by
  apply le_antisymm (path_exitTime_mono hUV ω)
  simpa only [ENNReal.coe_toNNReal hfinite.ne] using
    ContinuousPath.exitTime_le_of_notMem V ω ((ContinuousPath.exitTime U ω).toNNReal) hout

theorem pathExitEvent_mono {X : Type*} [PseudoMetricSpace X]
    {U V W A : Set X} (hUV : U⊆V) (hVW : V⊆W) (hA : A⊆Wᶜ) :
    pathExitEvent U A⊆pathExitEvent V A := by
  rintro ω ⟨hfinite,hpoint⟩
  have heq := path_exitTime_eq_of_subset_exit_not_mem hUV ω hfinite
    (fun h => hA hpoint (hVW h))
  exact ⟨by simpa only [←heq] using hfinite,by simpa only [←heq] using hpoint⟩

theorem measurableSet_pathExitEvent {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (U A : Set X)
    (hU : IsOpen U) (hA : MeasurableSet A) : MeasurableSet (pathExitEvent U A) := by
  have heval : Measurable (fun ω : ContinuousPath X => ω ((ContinuousPath.exitTime U ω).toNNReal)) := by
    simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using
      ContinuousPath.measurable_eval_untopD_exitTimeTop U hU
  exact (ContinuousPath.measurableSet_exitTime_lt_top U hU).inter (hA.preimage heval)

theorem pathExitEvent_expanding_ball_monotone {X : Type*} [NormedAddCommGroup X]
    (U A : Set X) (hA : A⊆Uᶜ) :
    Monotone (fun n : ℕ => pathExitEvent (U∩Metric.ball (0 : X) ((n : ℝ)+1)) A) := by
  intro n m hnm
  apply pathExitEvent_mono (W := U) ?_ inter_subset_left hA
  rintro x ⟨hxU,hxball⟩
  exact ⟨hxU,Metric.ball_subset_ball (by exact_mod_cast Nat.add_le_add_right hnm 1) hxball⟩

theorem iUnion_pathExitEvent_expanding_ball {X : Type*} [NormedAddCommGroup X]
    (U A : Set X) (hA : A⊆Uᶜ) :
    (⋃ n : ℕ,pathExitEvent (U∩Metric.ball (0 : X) ((n : ℝ)+1)) A)=pathExitEvent U A := by
  apply Subset.antisymm
  · intro ω hω
    obtain ⟨n,hn⟩ := mem_iUnion.mp hω
    exact pathExitEvent_mono inter_subset_left Subset.rfl hA hn
  · intro ω hω
    obtain ⟨n,hn⟩ := (exitTime_inter_expanding_ball_eventually_eq U ω hω.1).exists
    apply mem_iUnion.mpr
    refine ⟨n,?_⟩
    change ContinuousPath.exitTime (U∩Metric.ball 0 ((n : ℝ)+1)) ω < ⊤ ∧
      ω ((ContinuousPath.exitTime (U∩Metric.ball 0 ((n : ℝ)+1)) ω).toNNReal)∈A
    rw [hn]
    exact hω

end HarmonicMeasure.Approximation

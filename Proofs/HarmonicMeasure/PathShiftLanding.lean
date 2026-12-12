module

public import HarmonicMeasure.PathAnnularSurvival

@[expose] public section


/-! Literal first-hit landing identities, including time zero and equality
at an exit boundary. These are deterministic continuous-path facts. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X]

theorem coordinate_hit_closed_of_finite (K : Set X) (hK : IsClosed K)
    (ω : ContinuousPath X) (hfinite : ContinuousPath.exitTime Kᶜ ω≠⊤) :
    ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈K := by
  let T := (ContinuousPath.exitTime Kᶜ ω).toNNReal
  have hcoe : (T : ENNReal)=ContinuousPath.exitTime Kᶜ ω := ENNReal.coe_toNNReal hfinite
  obtain ⟨s,hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy Kᶜ hK.isOpen_compl T ω).mp
    (by rw [hcoe])
  have hLower := ContinuousPath.exitTime_le_of_notMem Kᶜ ω s hs
  have hTle : T ≤ (s : NNReal) := by
    apply ENNReal.coe_le_coe.mp
    simpa only [hcoe] using hLower
  have hsEq : (s : NNReal)=T := le_antisymm s.property hTle
  have hsK : ω s∈K := not_not.mp hs
  simpa only [hsEq] using hsK

theorem hit_position_eq_shift_hit_position (K : Set X) (ω : ContinuousPath X)
    (t : NNReal) (ht : (t : ENNReal) ≤ ContinuousPath.exitTime Kᶜ ω)
    (hfinite : ContinuousPath.exitTime Kᶜ ω≠⊤) :
    ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)=
      ContinuousPath.shift t ω
        ((ContinuousPath.exitTime Kᶜ (ContinuousPath.shift t ω)).toNNReal) := by
  have heq := path_exitTime_shift_add_of_le Kᶜ ω t ht
  have hAddFin : ContinuousPath.exitTime Kᶜ (ContinuousPath.shift t ω)+t < ⊤ := by
    rw [heq]
    exact lt_top_iff_ne_top.mpr hfinite
  have hShiftFin := (ENNReal.add_lt_top.mp hAddFin).1.ne
  have hTime := congrArg ENNReal.toNNReal heq
  rw [ENNReal.toNNReal_add hShiftFin ENNReal.coe_ne_top,ENNReal.toNNReal_coe] at hTime
  rw [ContinuousPath.shift_apply,add_comm,hTime]

theorem coordinate_mem_closedBall_of_le_exit
    (ω : ContinuousPath X) (z : X) (R : ℝ)
    (hStart : ω 0∈Metric.ball z R) (t : NNReal)
    (ht : (t : ENNReal) ≤ ContinuousPath.exitTime (Metric.ball z R) ω) :
    ω t∈Metric.closedBall z R := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact Metric.ball_subset_closedBall (ContinuousPath.mem_of_lt_exitTime _ ω t hlt)
  · have hfin : ContinuousPath.exitTime (Metric.ball z R) ω≠⊤ := by
      rw [←heq]
      exact ENNReal.coe_ne_top
    have hFront := ContinuousPath.coordinate_exitTime_mem_frontier
      (Metric.ball z R) Metric.isOpen_ball ω hStart hfin
    have htEq : t=(ContinuousPath.exitTime (Metric.ball z R) ω).toNNReal := by
      rw [←heq,ENNReal.toNNReal_coe]
    rw [htEq]
    exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      (frontier_subset_closure hFront)

end HarmonicMeasure.Approximation

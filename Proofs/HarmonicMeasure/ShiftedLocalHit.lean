module

public import HarmonicMeasure.PathShiftLanding

@[expose] public section


/-! A successful shifted local target hit produces the genuine global first
hit and a landing in the protected CLOSED ball, including boundary equality. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X]

theorem global_hit_landing_of_shifted_local_hit
    (K A : Set X) (hK : IsClosed K) (hAK : A⊆K)
    (ω : ContinuousPath X) (t : NNReal) (ht : (t : ENNReal) ≤ ContinuousPath.exitTime Kᶜ ω)
    (z : X) (R : ℝ) (hStart : ω t∈Metric.ball z R)
    (hLocal : ContinuousPath.exitTime Aᶜ (ContinuousPath.shift t ω) ≤
      ContinuousPath.exitTime (Metric.ball z R) (ContinuousPath.shift t ω))
    (hBall : ContinuousPath.exitTime (Metric.ball z R) (ContinuousPath.shift t ω) < ⊤) :
    ContinuousPath.exitTime Kᶜ ω < ⊤ ∧
      ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈K∩Metric.closedBall z R := by
  have hOrder := path_exitTime_mono (compl_subset_compl.mpr hAK) (ContinuousPath.shift t ω)
  have hShift : ContinuousPath.exitTime Kᶜ (ContinuousPath.shift t ω) < ⊤ :=
    (hOrder.trans hLocal).trans_lt hBall
  have heq := path_exitTime_shift_add_of_le Kᶜ ω t ht
  have hFin : ContinuousPath.exitTime Kᶜ ω < ⊤ := by
    rw [←heq]
    exact ENNReal.add_lt_top.mpr ⟨hShift,ENNReal.coe_lt_top⟩
  refine ⟨hFin,coordinate_hit_closed_of_finite K hK ω hFin.ne,?_⟩
  rw [hit_position_eq_shift_hit_position K ω t ht hFin.ne]
  apply coordinate_mem_closedBall_of_le_exit
    (ContinuousPath.shift t ω) z R
    (by simpa only [ContinuousPath.shift_apply,add_zero] using hStart)
  simpa only [ENNReal.coe_toNNReal hShift.ne] using hOrder.trans hLocal

end HarmonicMeasure.Approximation

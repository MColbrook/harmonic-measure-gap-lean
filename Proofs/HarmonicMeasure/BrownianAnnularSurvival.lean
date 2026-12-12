module

public import HarmonicMeasure.PathAnnularSurvival

@[expose] public section


/-! A true loss-of-survival estimate between nested spheres. The past event
is proved stopped-measurable, the future success probability is the proved
capacity lower bound, and success is pathwise disjoint from subsequent
survival. No independence or annular survival estimate is an input. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_annular_survival_loss (d : ℕ) (hd : 3 ≤ d)
    (K A : Set (Ambient d)) (hK : IsClosed K) (hA : IsCompact A)
    (hAK : A⊆K) (c : Ambient d) {R S : ℝ} (hR : 0 < R) (hRS : 4*R ≤ S)
    (hAball : A⊆Metric.closedBall c (R/4)) (x : Ambient d) (hx : x∈Metric.ball c R) :
    brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c S) ω < ContinuousPath.exitTime Kᶜ ω}+
      ((newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2))/2)*
        brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c R) ω < ContinuousPath.exitTime Kᶜ ω} ≤
      brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c R) ω < ContinuousPath.exitTime Kᶜ ω} := by
  let τ := ContinuousPath.exitTimeTop (Metric.ball c R)
  have hτ := ContinuousPath.isStoppingTime_exitTime (Metric.ball c R) Metric.isOpen_ball
  let E : Set (ContinuousPath (Ambient d)) :=
    {ω | ContinuousPath.exitTime (Metric.ball c R) ω < ContinuousPath.exitTime Kᶜ ω}
  let B : Set (ContinuousPath (Ambient d)) :=
    {ω | ContinuousPath.exitTime (Metric.ball c S) ω < ContinuousPath.exitTime Kᶜ ω}
  let H : Set (ContinuousPath (Ambient d)) :=
    {η | ContinuousPath.exitTime Aᶜ η < ContinuousPath.exitTime (Metric.ball c (4*R)) η}
  let C : Set (ContinuousPath (Ambient d)) := E∩
    (fun ω => ContinuousPath.shift ((ContinuousPath.exitTime (Metric.ball c R) ω).toNNReal) ω) ⁻¹' H
  have hEstop : MeasurableSet[hτ.measurableSpace] E :=
    measurableSet_exit_before_hit_stopped _ _ Metric.isOpen_ball hK
  have hE : MeasurableSet E := measurableSet_lt
    (ContinuousPath.measurable_exitTime _ Metric.isOpen_ball)
    (ContinuousPath.measurable_exitTime _ hK.isOpen_compl)
  have hH : MeasurableSet H := measurableSet_hit_before_exit _ _ hA.isClosed Metric.isOpen_ball
  have hFiniteE : E∩{ω | τ ω < ⊤}=E := by
    apply inter_eq_left.mpr
    intro ω hω
    change ContinuousPath.exitTime (Metric.ball c R) ω < ContinuousPath.exitTime Kᶜ ω at hω
    exact hω.trans_le le_top
  have h0 : ∀ᵐ ω ∂brownianMotionE x,ω 0=x :=
    SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
      isConservative_heatSemigroupE kolmogorovRegular_heatSemigroupE x
  have hState : ∀ᵐ ω ∂(brownianMotionE x).restrict (E∩{ω | τ ω < ⊤}),
      dist (ω ((τ ω).untopD 0)) c=R := by
    rw [hFiniteE]
    filter_upwards [ae_restrict_of_ae h0,ae_restrict_mem hE] with ω hω hmem
    have hfin : ContinuousPath.exitTime (Metric.ball c R) ω≠⊤ := (hmem.trans_le le_top).ne
    have hFront := ContinuousPath.coordinate_exitTime_mem_frontier _ Metric.isOpen_ball ω
      (by rw [hω];exact hx) hfin
    simpa only [τ,ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using
      (Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hFront))
  have hLower := brownian_stopped_one_annulus_hit_lower d hd A hA c hR hAball x τ hτ E hEstop hState
  rw [hFiniteE] at hLower
  have hLower' : ((newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2))/2)*
      brownianMotionE x E ≤ brownianMotionE x C := by
    simpa only [τ,ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime,C,H] using hLower
  have hShift := ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have hC : MeasurableSet C := hE.inter (by
    simpa only [τ,ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hH.preimage hShift)
  have hRS' : R ≤ S := (by linarith : R ≤ 4*R).trans hRS
  have hUW : Metric.ball c R⊆Metric.ball c S := Metric.ball_subset_ball hRS'
  have hVW : Metric.ball c (4*R)⊆Metric.ball c S := Metric.ball_subset_ball hRS
  have hDis : Disjoint B C := disjoint_survival_future_hit _ _ _ _ _ hUW hVW hAK
  have hBE : B⊆E := fun ω hω => (path_exitTime_mono hUW ω).trans_lt hω
  calc
    _ ≤ brownianMotionE x B+brownianMotionE x C := add_le_add le_rfl hLower'
    _ = brownianMotionE x (B∪C) := (measure_union hDis hC).symm
    _ ≤ _ := measure_mono (union_subset hBE inter_subset_left)

end HarmonicMeasure.Heat

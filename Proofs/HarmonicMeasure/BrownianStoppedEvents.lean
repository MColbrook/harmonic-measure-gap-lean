module

public import HarmonicMeasure.BrownianOneAnnulus

@[expose] public section


/-! Strong Markov with a genuine stopped-measurable past event and an
arbitrary measurable future event, including infinite stopping times. The
pinned MarkovProcess theorem of Scott Armstrong is reused directly. The
annular application discharges the future hitting lower bound using the
actual proved capacity bound, rather than assuming a crossing probability. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

set_option backward.isDefEq.respectTransparency false in
theorem brownian_stopped_future_event_eq (d : ℕ) (x : Ambient d)
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (E : Set (ContinuousPath (Ambient d))) (hE : MeasurableSet[hτ.measurableSpace] E)
    (H : Set (ContinuousPath (Ambient d))) (hH : MeasurableSet H) :
    brownianMotionE x ((E∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H)=
    ∫⁻ ω in E∩{ω | τ ω < ⊤},brownianMotionE (ω ((τ ω).untopD 0)) H ∂brownianMotionE x := by
  have hs := ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have heval := ContinuousPath.measurable_eval_untopD_stoppingTime τ hτ
  have hRestart := (isFellerKernelSemigroupE (E := Ambient d)).continuousProcess_restrict_map_shift_stoppingTime_lt_top
    heatSemigroupE isConservative_heatSemigroupE kolmogorovRegular_heatSemigroupE x τ hτ E hE
  have hRestart' : ((brownianMotionE x).restrict (E∩{ω | τ ω < ⊤})).map
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω)=
      ((brownianMotionE x).restrict (E∩{ω | τ ω < ⊤})).bind
        (fun ω => brownianMotionE (ω ((τ ω).untopD 0))) := by
    simpa only [brownianMotionE,Kernel.comap,Kernel.coe_mk,Function.comp_def] using hRestart
  have heq := congrArg (fun ν : Measure (ContinuousPath (Ambient d)) => ν H) hRestart'
  have hbind : Measurable (fun ω : ContinuousPath (Ambient d) =>
      brownianMotionE (ω ((τ ω).untopD 0))) := by
    simpa only [Function.comp_def] using brownianMotionE.measurable.comp heval
  rw [Measure.map_apply hs hH,Measure.restrict_apply (hH.preimage hs),
    Measure.bind_apply hH hbind.aemeasurable] at heq
  rw [inter_comm (E∩{ω | τ ω < ⊤})]
  exact heq

theorem brownian_stopped_future_event_lower (d : ℕ) (x : Ambient d)
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (E : Set (ContinuousPath (Ambient d))) (hE : MeasurableSet[hτ.measurableSpace] E)
    (H : Set (ContinuousPath (Ambient d))) (hH : MeasurableSet H) (p : ENNReal)
    (hLower : ∀ᵐ ω ∂(brownianMotionE x).restrict (E∩{ω | τ ω < ⊤}),
      p ≤ brownianMotionE (ω ((τ ω).untopD 0)) H) :
    p*brownianMotionE x (E∩{ω | τ ω < ⊤}) ≤
      brownianMotionE x ((E∩{ω | τ ω < ⊤})∩
        (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H) := by
  rw [brownian_stopped_future_event_eq d x τ hτ E hE H hH]
  calc
    _ = ∫⁻ _ω,p ∂(brownianMotionE x).restrict (E∩{ω | τ ω < ⊤}) := by
      simp only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    _ ≤ _ := lintegral_mono_ae hLower

theorem brownian_stopped_one_annulus_hit_lower (d : ℕ) (hd : 3 ≤ d)
    (A : Set (Ambient d)) (hA : IsCompact A) (c : Ambient d)
    {R : ℝ} (hR : 0 < R) (hAball : A⊆Metric.closedBall c (R/4)) (x : Ambient d)
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (E : Set (ContinuousPath (Ambient d))) (hE : MeasurableSet[hτ.measurableSpace] E)
    (hState : ∀ᵐ ω ∂(brownianMotionE x).restrict (E∩{ω | τ ω < ⊤}),
      dist (ω ((τ ω).untopD 0)) c=R) :
    ((newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2))/2)*
      brownianMotionE x (E∩{ω | τ ω < ⊤}) ≤
    brownianMotionE x ((E∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹'
        {η | ContinuousPath.exitTime Aᶜ η < ContinuousPath.exitTime (Metric.ball c (4*R)) η}) := by
  apply brownian_stopped_future_event_lower d x τ hτ E hE _
    (measurableSet_hit_before_exit A _ hA.isClosed Metric.isOpen_ball)
  exact hState.mono (fun ω hω => brownian_hit_before_outer_ball_lower d hd A hA c hR hAball _ hω)

end HarmonicMeasure.Heat

module

public import HarmonicMeasure.CountableStoppedUpper
public import BrownianNestedExit

@[expose] public section


/-! Actual Brownian ball exits after a possibly infinite stopping time are
finite outside a null event. Countable selected balls keep one null event. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownianPathLaw_shifted_ball_exit_infinite_null
    (d : ℕ) (hd : 1 ≤ d) (σ : Measure (Ambient d))
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (z : Ambient d) (R : ℝ) (hR : 0 < R) :
    brownianPathLaw d σ ({ω | τ ω < ⊤}∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹'
        {η | ContinuousPath.exitTime (Metric.ball z R) η=⊤})=0 := by
  let H := {η : ContinuousPath (Ambient d) | ContinuousPath.exitTime (Metric.ball z R) η=⊤}
  have hH : MeasurableSet H :=
    (ContinuousPath.measurable_exitTime _ Metric.isOpen_ball) (measurableSet_singleton ⊤)
  have hZero (x : Ambient d) : brownianMotionE x H=0 := by
    have hf := brownian_exit_ae_finite_of_subset_ball d hd (Metric.ball z R) z hR (subset_refl _) x
    simpa only [H,not_lt,top_le_iff] using ae_iff.mp hf
  let S := {ω : ContinuousPath (Ambient d) | τ ω < ⊤}∩
    (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H
  have hS : MeasurableSet S :=
    (measurableSet_lt hτ.measurable' measurable_const).inter
      (hH.preimage (ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ))
  have hEach (x : Ambient d) : brownianMotionE x S=0 := by
    have hb := brownian_stopped_future_event_upper d x τ hτ univ MeasurableSet.univ H hH 0
      (Eventually.of_forall (fun ω => by rw [hZero]))
    apply le_antisymm _ bot_le
    simpa only [S,univ_inter,zero_mul,bot_eq_zero] using hb
  change brownianPathLaw d σ S=0
  rw [brownianPathLaw,Measure.bind_apply hS brownianMotionE.measurable.aemeasurable]
  exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all σ hEach)

theorem brownianPathLaw_countable_shifted_ball_exit_infinite_null
    (d : ℕ) (hd : 1 ≤ d) (σ : Measure (Ambient d))
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    {I : Type*} [Countable I] (z : I → Ambient d) (R : I → ℝ) (hR : ∀ i,0 < R i) :
    brownianPathLaw d σ (⋃ i,{ω | τ ω < ⊤}∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹'
        {η | ContinuousPath.exitTime (Metric.ball (z i) (R i)) η=⊤})=0 :=
  measure_iUnion_null (fun i => brownianPathLaw_shifted_ball_exit_infinite_null
    d hd σ τ hτ (z i) (R i) (hR i))

end HarmonicMeasure.Heat

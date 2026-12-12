module

public import HarmonicMeasure.BrownianStoppedEvents

@[expose] public section


/-! Upper estimates for a measurable future event after a genuine stopping
time. The past event is measured in the actual stopped sigma algebra. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_stopped_future_event_upper (d : ℕ) (x : Ambient d)
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (E : Set (ContinuousPath (Ambient d))) (hE : MeasurableSet[hτ.measurableSpace] E)
    (H : Set (ContinuousPath (Ambient d))) (hH : MeasurableSet H) (p : ENNReal)
    (hUpper : ∀ᵐ ω ∂(brownianMotionE x).restrict (E∩{ω | τ ω < ⊤}),
      brownianMotionE (ω ((τ ω).untopD 0)) H ≤ p) :
    brownianMotionE x ((E∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H) ≤
      p*brownianMotionE x (E∩{ω | τ ω < ⊤}) := by
  rw [brownian_stopped_future_event_eq d x τ hτ E hE H hH]
  calc
    _ ≤ ∫⁻ _ω,p ∂(brownianMotionE x).restrict (E∩{ω | τ ω < ⊤}) :=
      lintegral_mono_ae hUpper
    _ = _ := by
      simp only [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]

end HarmonicMeasure.Heat

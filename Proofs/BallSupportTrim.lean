module

public import BadHessianDomain

@[expose] public section


/-! Passing from the actual unit-ball bad integral to a genuine cutoff
supported there. Full bad-set integrability is proved from the literal
support identity and the unweighted integrable bound. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem ball_supported_weighted_bad_integral_le (d : ℕ) (v ψ : Ambient d → ℝ) (R : ℝ)
    (hv : Measurable v) (hvPos : ∀ x,0<v x) (hψ : Measurable ψ)
    (hψBounds : ∀ x,0≤ψ x ∧ ψ x≤1) (hSupp : tsupport ψ⊆Metric.closedBall (0 : Ambient d) R)
    (C : ℝ) (hi : IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖)
      (Metric.closedBall (0 : Ambient d) R∩{y | C*energyWeight v y<‖rawHessian v y‖})) :
    IntegrableOn (fun x => ψ x*(energyWeight v x+‖rawHessian v x‖))
      {y | C*energyWeight v y<‖rawHessian v y‖} ∧
      (∫ x in {y | C*energyWeight v y<‖rawHessian v y‖},ψ x*(energyWeight v x+‖rawHessian v x‖))≤
        ∫ x in Metric.closedBall (0 : Ambient d) R∩{y | C*energyWeight v y<‖rawHessian v y‖},
          energyWeight v x+‖rawHessian v x‖ := by
  let D : Set (Ambient d) := {y | C*energyWeight v y<‖rawHessian v y‖}
  let K : Set (Ambient d) := Metric.closedBall (0 : Ambient d) R∩D
  let g : Ambient d → ℝ := fun x => energyWeight v x+‖rawHessian v x‖
  let f : Ambient d → ℝ := fun x => ψ x*g x
  have hD : MeasurableSet D := measurableSet_badHessian d v hv C
  have hK : MeasurableSet K := measurableSet_closedBall.inter hD
  have hg0 (x : Ambient d) : 0≤g x := add_nonneg (pointWeight_nonnegative _ _ (hvPos x)) (norm_nonneg _)
  have hf0 (x : Ambient d) : 0≤f x := mul_nonneg (hψBounds x).1 (hg0 x)
  have hGrad := arbitrary_gradient_measurable d v
  have hN : Measurable (fun x => ‖gradient v x‖^2) := by fun_prop
  have hg : Measurable g := (hN.div hv).add (arbitrary_rawHessian_norm_measurable d v)
  have hf : Measurable f := hψ.mul hg
  have hψZero (x : Ambient d) (hx : x∉Metric.closedBall (0 : Ambient d) R) : ψ x=0 := by
    by_contra hn
    exact hx (hSupp (subset_tsupport ψ (show x∈Function.support ψ from hn)))
  have hInd : D.indicator f=K.indicator f := by
    funext x
    by_cases hxD : x∈D
    · rw [indicator_of_mem hxD]
      by_cases hxK : x∈Metric.closedBall (0 : Ambient d) R
      · rw [indicator_of_mem (show x∈K from ⟨hxK,hxD⟩)]
      · rw [indicator_of_notMem (show x∉K from fun hx => hxK hx.1)]
        dsimp only [f]
        rw [hψZero x hxK,zero_mul]
    · rw [indicator_of_notMem hxD,indicator_of_notMem (show x∉K from fun hx => hxD hx.2)]
  have hPoint (x : Ambient d) : f x≤g x := mul_le_of_le_one_left (hg0 x) (hψBounds x).2
  have hiK : IntegrableOn f K := by
    apply hi.mono' hf.aestronglyMeasurable
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf0 x)];exact hPoint x
  have hiD : IntegrableOn f D := by
    apply (integrable_indicator_iff hD).mp
    rw [hInd]
    exact (integrable_indicator_iff hK).mpr hiK
  refine ⟨hiD,?_⟩
  calc
    (∫ x in D,f x)=(∫ x in K,f x) := by rw [←integral_indicator hD,←integral_indicator hK,hInd]
    _≤∫ x in K,g x := integral_mono_ae hiK hi (ae_of_all _ hPoint)

end HarmonicMeasure.Contact

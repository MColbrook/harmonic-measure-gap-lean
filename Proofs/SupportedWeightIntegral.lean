module

public import WeightedDomainSupport

@[expose] public section


/-! True integrability and weighted comparison on an arbitrary measurable
supporting set; no default nonintegrable integral is used. -/
noncomputable section
open Filter MeasureTheory Set
namespace HarmonicMeasure.Contact

theorem supported_weight_integral_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (K : Set E) (hK : MeasurableSet K)
    (g ω : E → ℝ) (hg0 : ∀x,0≤g x) (hω : Measurable ω)
    (hωB : ∀x,0≤ω x ∧ ω x≤1) (hZero : ∀x,x∉K → ω x=0)
    (hi : IntegrableOn g K μ) :
    Integrable (fun x => ω x*g x) μ ∧
      (∫x,ω x*g x ∂μ)≤∫x in K,g x ∂μ := by
  let f : E → ℝ := fun x => ω x*g x
  have hf0 : ∀x,0≤f x := fun x => mul_nonneg (hωB x).1 (hg0 x)
  have hPoint : ∀x,f x≤g x := fun x => mul_le_of_le_one_left (hg0 x) (hωB x).2
  have hf : AEStronglyMeasurable f (μ.restrict K) := hω.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hiK : IntegrableOn f K μ := by
    apply hi.mono' hf
    exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hf0 x)];exact hPoint x
  have hInd : K.indicator f=f := by
    funext x
    by_cases hx : x∈K
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx]
      dsimp only [f]
      rw [hZero x hx,zero_mul]
  have hTotal : Integrable f μ := by
    rw [←hInd]
    exact (integrable_indicator_iff hK).mpr hiK
  refine ⟨hTotal,?_⟩
  calc
    (∫x,f x ∂μ)=(∫x in K,f x ∂μ) := by rw [←integral_indicator hK,hInd]
    _≤∫x in K,g x ∂μ := integral_mono_ae hiK hi (ae_of_all _ hPoint)

end HarmonicMeasure.Contact

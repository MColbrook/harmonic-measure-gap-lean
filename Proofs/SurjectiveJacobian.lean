module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section


/-! Weighted area domination for a genuinely surjective differentiable map.
Reuses Mathlib's addHaar_image_le_lintegral_abs_det_fderiv, authored by
Sébastien Gouëzel (Apache2.0), at the pinned Mathlib revision. No injective
selection of contact points and no desired weighted-area premise is used. -/
noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ENNReal
namespace HarmonicMeasure.Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def coveringJacobianMeasure (μ : Measure E) (S : Set E) (f : E → E) (f' : E → E →L[ℝ] E) : Measure E :=
  Measure.map f ((μ.restrict S).withDensity (fun x => ENNReal.ofReal |(f' x).det|))

theorem measure_le_coveringJacobianMeasure (μ : Measure E) [IsAddHaarMeasure μ]
    (S : Set E) (hS : MeasurableSet S) (f : E → E) (hf : Measurable f)
    (f' : E → E →L[ℝ] E) (hderiv : ∀ x∈S,HasFDerivWithinAt f (f' x) S x)
    (hsurj : f '' S=univ) : μ≤coveringJacobianMeasure μ S f f' := by
  apply Measure.le_iff.mpr
  intro B hB
  have hpre : MeasurableSet (f ⁻¹' B) := hf hB
  have himage : f '' (S∩f ⁻¹' B)=B := by
    ext y
    constructor
    · rintro ⟨x,⟨hxS,hxB⟩,rfl⟩
      exact hxB
    · intro hy
      have hyim : y∈f '' S := by rw [hsurj];exact mem_univ _
      obtain ⟨x,hxS,rfl⟩ := hyim
      exact ⟨x,⟨hxS,hy⟩,rfl⟩
  have harea := addHaar_image_le_lintegral_abs_det_fderiv μ (hS.inter hpre)
    (fun x hx => (hderiv x hx.1).mono inter_subset_left)
  rw [himage] at harea
  change μ B≤(Measure.map f ((μ.restrict S).withDensity (fun x => ENNReal.ofReal |(f' x).det|))) B
  rw [Measure.map_apply hf hB,withDensity_apply _ hpre,
    Measure.restrict_restrict hpre,inter_comm (f ⁻¹' B) S]
  exact harea

theorem lintegral_le_surjective_jacobian (μ : Measure E) [IsAddHaarMeasure μ]
    (S : Set E) (hS : MeasurableSet S) (f : E → E) (hf : Measurable f)
    (f' : E → E →L[ℝ] E) (hderiv : ∀ x∈S,HasFDerivWithinAt f (f' x) S x)
    (hsurj : f '' S=univ) (hq : Measurable (fun x => ENNReal.ofReal |(f' x).det|))
    (ψ : E → ℝ≥0∞) (hψ : Measurable ψ) :
    (∫⁻ y,ψ y ∂μ)≤∫⁻ x in S,ENNReal.ofReal |(f' x).det| *ψ (f x) ∂μ := by
  calc
    _≤∫⁻ y,ψ y ∂coveringJacobianMeasure μ S f f' :=
      lintegral_mono' (measure_le_coveringJacobianMeasure μ S hS f hf f' hderiv hsurj) le_rfl
    _=(∫⁻ x,ψ (f x) ∂(μ.restrict S).withDensity (fun x => ENNReal.ofReal |(f' x).det|)) := by
      unfold coveringJacobianMeasure
      exact lintegral_map' hψ.aemeasurable hf.aemeasurable
    _=_ := by
      simpa only [Pi.mul_apply,Function.comp_def] using lintegral_withDensity_eq_lintegral_mul (μ.restrict S) hq (hψ.comp hf)

end HarmonicMeasure.Analytic

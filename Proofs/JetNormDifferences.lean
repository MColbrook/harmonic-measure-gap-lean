module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section


/-! Exact isometries for differences of actual derivative jets, values and
Riesz gradients. These are Mathlib's standard currying and Riesz isometries. -/
noncomputable section
open InnerProductSpace
namespace HarmonicMeasure.Contact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem value_difference_norm_eq_zero_jet (f g : E → ℝ) (x : E) :
    ‖f x-g x‖=‖iteratedFDeriv ℝ 0 f x-iteratedFDeriv ℝ 0 g x‖ := by
  simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
  rw [←map_sub,LinearIsometryEquiv.norm_map]

theorem fderiv_difference_norm_eq_one_jet (f g : E → ℝ) (x : E) :
    ‖fderiv ℝ f x-fderiv ℝ g x‖=
      ‖iteratedFDeriv ℝ 1 f x-iteratedFDeriv ℝ 1 g x‖ := by
  have he (h : E → ℝ) : iteratedFDeriv ℝ 1 h x=
      (continuousMultilinearCurryFin1 ℝ E ℝ).symm (fderiv ℝ h x) := by
    ext m
    simp only [iteratedFDeriv_one_apply,continuousMultilinearCurryFin1_symm_apply]
  rw [he f,he g,←map_sub,LinearIsometryEquiv.norm_map]

theorem gradient_difference_norm_eq_one_jet (f g : E → ℝ) (x : E) :
    ‖gradient f x-gradient g x‖=
      ‖iteratedFDeriv ℝ 1 f x-iteratedFDeriv ℝ 1 g x‖ := by
  change ‖(toDual ℝ E).symm (fderiv ℝ f x)-(toDual ℝ E).symm (fderiv ℝ g x)‖=_
  rw [←map_sub,LinearIsometryEquiv.norm_map]
  exact fderiv_difference_norm_eq_one_jet f g x

end HarmonicMeasure.Contact

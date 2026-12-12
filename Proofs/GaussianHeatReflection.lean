module

public import GaussianHeatConvolution
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section


/-! Equality of the two literal heat-convolution coordinate conventions. -/
noncomputable section
open Filter MeasureTheory
open HarmonicMeasure.Reduction
namespace HarmonicMeasure.Annular

theorem heatConvolution_eq_reflected (d : ℕ) (f : Ambient d → ℝ) (t : ℝ) (x : Ambient d) :
    heatConvolution d f t x=∫ y,Heat.kernel d t (x-y)*f y := by
  have he : ∀ y : Ambient d,x-(x-y)=y := fun y => by abel
  simpa only [heatConvolution,he] using
    (integral_sub_left_eq_self (fun y => Heat.kernel d t y*f (x-y)) volume x).symm

theorem gaussian_reflected_heat_integrable (d : ℕ) (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    Integrable (fun y => Heat.kernel d t (x-y)*f y) := by
  have hi := gaussian_heat_convolution_integrable d f hf P C hC hbound ht x
  have he : ∀ y : Ambient d,x-(x-y)=y := fun y => by abel
  apply (integrable_comp_sub_left (fun y => Heat.kernel d t (x-y)*f y) x).mp
  simpa only [he] using hi

end HarmonicMeasure.Annular

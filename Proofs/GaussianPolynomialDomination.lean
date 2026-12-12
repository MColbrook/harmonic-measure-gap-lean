module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section


/-! Gaussian domination for genuinely polynomially bounded measurable data.
The integrable dominating functions below justify actual Bochner integrals;
no convention assigning zero to a nonintegrable integral is used. -/
noncomputable section
open Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem polynomial_mul_gaussian_le (P : ℕ) (b r : ℝ) (hb : 0<b) (hr : 0≤r) :
    (1+r)^P*Real.exp (-b*r^2)≤
      Real.exp ((P : ℝ)^2/(2*b))*Real.exp (-(b/2)*r^2) := by
  have hpow : (1+r)^P≤Real.exp ((P : ℝ)*r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp r]) P
  have hquad₁ : (P : ℝ)*r-(b/2)*r^2≤(P : ℝ)^2/(2*b) := by
    apply (le_div_iff₀ (by positivity : 0<2*b)).mpr
    nlinarith [sq_nonneg (b*r-(P : ℝ))]
  calc
    (1+r)^P*Real.exp (-b*r^2)≤Real.exp ((P : ℝ)*r)*Real.exp (-b*r^2) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _=Real.exp ((P : ℝ)*r-b*r^2) := by rw [←Real.exp_add];congr 1;ring
    _≤Real.exp ((P : ℝ)^2/(2*b)-(b/2)*r^2) := Real.exp_le_exp.mpr (by nlinarith)
    _=Real.exp ((P : ℝ)^2/(2*b))*Real.exp (-(b/2)*r^2) := by
      rw [←Real.exp_add];congr 1;ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_polynomial_mul_gaussian (P : ℕ) (b : ℝ) (hb : 0<b) :
    Integrable (fun y : E => (1+‖y‖)^P*Real.exp (-b*‖y‖^2)) := by
  have hcomplex := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := ((b/2 : ℝ) : ℂ)) (by simpa using (half_pos hb)) 0 (0 : E)
  have hgauss : Integrable (fun y : E => Real.exp (-(b/2)*‖y‖^2)) := by
    simpa [Complex.norm_exp,pow_two] using hcomplex.norm
  refine (hgauss.const_mul (Real.exp ((P : ℝ)^2/(2*b)))).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact polynomial_mul_gaussian_le P b ‖y‖ hb (norm_nonneg y)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem polynomially_bounded_gaussian_integrable (f : E → F)
    (hf : AEStronglyMeasurable f volume) (P : ℕ) (C b : ℝ) (hb : 0<b)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) :
    Integrable (fun y => Real.exp (-b*‖y‖^2) • f y) := by
  refine ((integrable_polynomial_mul_gaussian (E := E) P b hb).const_mul C).mono'
    ((by fun_prop : Continuous (fun y : E => Real.exp (-b*‖y‖^2))).aestronglyMeasurable.smul hf) ?_
  filter_upwards [] with y
  rw [norm_smul,Real.norm_eq_abs,Real.abs_exp]
  calc
    Real.exp (-b*‖y‖^2)*‖f y‖≤Real.exp (-b*‖y‖^2)*(C*(1+‖y‖)^P) :=
      mul_le_mul_of_nonneg_left (hbound y) (Real.exp_nonneg _)
    _=C*((1+‖y‖)^P*Real.exp (-b*‖y‖^2)) := by ring

end HarmonicMeasure.Annular

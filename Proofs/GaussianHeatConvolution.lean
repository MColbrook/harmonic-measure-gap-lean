module

public import GaussianPolynomialDomination
public import EuclideanHeatKernel

@[expose] public section


/-! Actual heat convolution of polynomially bounded measurable functions.
The integrability statement precedes the definition's use in identities. -/
noncomputable section
open Filter MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem one_add_norm_sub_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    1+‖x-y‖≤(1+‖x‖)*(1+‖y‖) := by
  have ht := norm_sub_le x y
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

theorem gaussian_heat_convolution_integrable (d : ℕ) (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    Integrable (fun y => Heat.kernel d t y*f (x-y)) := by
  have hb : ∀ y,‖f (x-y)‖≤(C*(1+‖x‖)^P)*(1+‖y‖)^P := by
    intro y
    calc
      ‖f (x-y)‖≤C*(1+‖x-y‖)^P := hbound (x-y)
      _≤C*((1+‖x‖)*(1+‖y‖))^P := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (one_add_norm_sub_le x y) _) hC
      _=(C*(1+‖x‖)^P)*(1+‖y‖)^P := by rw [mul_pow];ring
  have hi := polynomially_bounded_gaussian_integrable (fun y => f (x-y))
    ((hf.comp (continuous_const.sub continuous_id).measurable).aestronglyMeasurable)
    P (C*(1+‖x‖)^P) (1/(4*t)) (by positivity) hb
  have hh := hi.const_mul ((4*Real.pi*t)^(-(d : ℝ)/2))
  convert hh using 1
  funext y
  simp only [Heat.kernel,smul_eq_mul]
  ring

def heatConvolution (d : ℕ) (f : Ambient d → ℝ) (t : ℝ) (x : Ambient d) : ℝ :=
  ∫ y,Heat.kernel d t y*f (x-y)

end HarmonicMeasure.Annular

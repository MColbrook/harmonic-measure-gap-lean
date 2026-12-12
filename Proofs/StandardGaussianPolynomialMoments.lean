module

public import GaussianHeatConvolution
public import HeatGaussianMeasure

@[expose] public section


/-! Polynomial moments of the manuscript's literal K_(1/2)-density mark
law. These are transported from actual volume integrability; no IsGaussian
identification or unproved moment assumption is inserted. -/
noncomputable section
open Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem standardGaussian_polynomial_integrable (d P : ℕ) :
    Integrable (fun z : Ambient d => (1+‖z‖)^P) (Heat.standardGaussian d) := by
  have hhalf : (0 : ℝ)<1/2 := by norm_num
  have hi := gaussian_heat_convolution_integrable d (fun z : Ambient d => (1+‖z‖)^P)
    (by fun_prop) P 1 (by norm_num) (fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),one_mul]) hhalf 0
  unfold Heat.standardGaussian
  apply (integrable_withDensity_iff_integrable_smul'
    (Heat.kernel_contDiff d (1/2)).continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  convert hi using 1
  funext z
  rw [ENNReal.toReal_ofReal (Heat.kernel_pos d hhalf z).le,smul_eq_mul]
  simp only [zero_sub,norm_neg]

theorem standardGaussian_one_add_norm_sq_integrable (d : ℕ) :
    Integrable (fun z : Ambient d => 1+‖z‖^2) (Heat.standardGaussian d) := by
  refine (standardGaussian_polynomial_integrable d 2).mono' (by fun_prop) ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg z]

end HarmonicMeasure.Annular

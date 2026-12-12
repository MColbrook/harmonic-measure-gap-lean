module

public import StandardGaussianPolynomialMoments
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! Exact transport from the literal Gaussian mark measure to each heat
kernel measure, followed by its finite first spatial moment. No Gaussian-law
identification is assumed; the existing actual kernel rescaling is reused. -/
noncomputable section
open Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem standardGaussian_scale_eq_heatMeasure (d : ℕ) (ρ : ℝ) (hρ : 0<ρ) :
    (Heat.standardGaussian d).map (fun z => (Real.sqrt 2*ρ) • z)=
      volume.withDensity (fun y => ENNReal.ofReal (Heat.kernel d (ρ^2) y)) := by
  apply Measure.ext_of_lintegral _
  intro F hF
  rw [lintegral_map' hF.aemeasurable (measurable_const_smul (Real.sqrt 2*ρ)).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul volume
      (Heat.kernel_contDiff d (ρ^2)).continuous.measurable.ennreal_ofReal hF]
  exact (Heat.lintegral_kernel_mark_rescale d hρ hF).symm

theorem standardGaussian_norm_integrable (d : ℕ) :
    Integrable (fun z : Ambient d => ‖z‖) (Heat.standardGaussian d) := by
  refine (standardGaussian_polynomial_integrable d 1).mono' continuous_norm.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by simp only [norm_norm,pow_one];linarith

theorem heat_kernel_first_moment_scale (d : ℕ) (ρ : ℝ) (hρ : 0<ρ) :
    Integrable (fun z : Ambient d => Heat.kernel d (ρ^2) z*‖z‖) ∧
      (∫ z : Ambient d,Heat.kernel d (ρ^2) z*‖z‖)=
        (Real.sqrt 2*ρ)*(∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d) := by
  have ht : 0<ρ^2 := sq_pos_of_pos hρ
  have hi := gaussian_heat_convolution_integrable d (fun z : Ambient d => ‖z‖) measurable_norm
    1 1 (by norm_num) (fun z => by simp only [norm_norm,pow_one,one_mul];linarith) ht 0
  refine ⟨by simpa only [zero_sub,norm_neg] using hi,?_⟩
  have hDensity : (∫ z : Ambient d,‖z‖ ∂volume.withDensity
      (fun z => ENNReal.ofReal (Heat.kernel d (ρ^2) z)))=
      ∫ z : Ambient d,Heat.kernel d (ρ^2) z*‖z‖ := by
    rw [integral_withDensity_eq_integral_toReal_smul
      (Heat.kernel_contDiff d (ρ^2)).continuous.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (ENNReal.ofReal (Heat.kernel d (ρ^2) z)).toReal • ‖z‖=Heat.kernel d (ρ^2) z*‖z‖
      rw [ENNReal.toReal_ofReal (Heat.kernel_pos d ht z).le,smul_eq_mul]
  calc
    (∫ z : Ambient d,Heat.kernel d (ρ^2) z*‖z‖)=
        ∫ z : Ambient d,‖z‖ ∂volume.withDensity (fun z => ENNReal.ofReal (Heat.kernel d (ρ^2) z)) := hDensity.symm
    _=∫ z : Ambient d,‖z‖ ∂(Heat.standardGaussian d).map (fun z => (Real.sqrt 2*ρ) • z) := by
      rw [standardGaussian_scale_eq_heatMeasure d ρ hρ]
    _=∫ z : Ambient d,‖(Real.sqrt 2*ρ) • z‖ ∂Heat.standardGaussian d :=
      integral_map (measurable_const_smul (Real.sqrt 2*ρ)).aemeasurable continuous_norm.aestronglyMeasurable
    _=(Real.sqrt 2*ρ)*(∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d) := by
      simp_rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<Real.sqrt 2*ρ)]
      rw [integral_const_mul]

end HarmonicMeasure.Annular

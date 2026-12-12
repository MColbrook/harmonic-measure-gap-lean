module

public import HeatGaussianMeasure

@[expose] public section


/-! The exact manuscript Gaussian expectation representation, for every
measurable positive extended test. The standard Gaussian has the literal
(2*pi)^(-d/2) exp(-norm(z)^2/2) density, and the shift is sqrt(2)*rho*z. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem density_gaussian_representation (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {ρ : ℝ} (hρ : 0<ρ) {Φ : Ambient d → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ x,Φ x*ENNReal.ofReal (density d μ (ρ^2) x))=
      ∫⁻ y,(∫⁻ z,Φ (y+(Real.sqrt 2*ρ) • z) ∂standardGaussian d) ∂μ := by
  have hmK (x : Ambient d) : Measurable (fun y => ENNReal.ofReal (kernel d (ρ^2) (x-y))) :=
    ((kernel_contDiff d (ρ^2)).continuous.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  have hm : Measurable (fun p : Ambient d × Ambient d =>
      Φ p.1*ENNReal.ofReal (kernel d (ρ^2) (p.1-p.2))) := by
    have hk : Measurable (fun p : Ambient d × Ambient d => ENNReal.ofReal (kernel d (ρ^2) (p.1-p.2))) := by
      unfold kernel;fun_prop
    exact (hΦ.comp measurable_fst).mul hk
  simp_rw [ofReal_density d μ (sq_pos_of_pos hρ)]
  calc
    _ = ∫⁻ x,∫⁻ y,Φ x*ENNReal.ofReal (kernel d (ρ^2) (x-y)) ∂μ := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun x => (lintegral_const_mul (Φ x) (hmK x)).symm
    _ = ∫⁻ y,(∫⁻ x,Φ x*ENNReal.ofReal (kernel d (ρ^2) (x-y))) ∂μ :=
      lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun y => by
        have hs := lintegral_add_right_eq_self (μ := (volume : Measure (Ambient d)))
          (fun x => Φ x*ENNReal.ofReal (kernel d (ρ^2) (x-y))) y
        calc
          _ = ∫⁻ w,ENNReal.ofReal (kernel d (ρ^2) w)*Φ (y+w) := by
            change (∫⁻ x,Φ x*ENNReal.ofReal (kernel d (ρ^2) (x-y)))=
              ∫⁻ w,ENNReal.ofReal (kernel d (ρ^2) w)*Φ (y+w)
            rw [←hs]
            apply lintegral_congr_ae
            exact ae_of_all _ fun w => by
              change Φ (w+y)*ENNReal.ofReal (kernel d (ρ^2) (w+y-y))=
                ENNReal.ofReal (kernel d (ρ^2) w)*Φ (y+w)
              rw [add_sub_cancel_right,add_comm w y]
              exact mul_comm _ _
          _ = _ := lintegral_kernel_mark_rescale d hρ
            (hΦ.comp (continuous_const.add continuous_id).measurable)

end HarmonicMeasure.Heat

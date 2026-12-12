module

public import HeatRadialGaussian
public import HeatOperator

@[expose] public section


/-! Literal radial-ball integration of the Gaussian against an arbitrary
finite source, by the positive primitive and Tonelli. No ball-growth or
source density is assumed for this identity. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem gaussian_source_lintegral_ball (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    (∫⁻ y,ENNReal.ofReal (Real.exp (-‖x-y‖^2/(4*t))) ∂μ)=
      ∫⁻ r in Ioi (0 : ℝ),ENNReal.ofReal (radialGaussianWeight t r)*μ (Metric.ball x r) := by
  let H : Ambient d × ℝ → ℝ≥0∞ :=
    {p | ‖x-p.1‖<p.2}.indicator (fun p => ENNReal.ofReal (radialGaussianWeight t p.2))
  have hset : MeasurableSet {p : Ambient d × ℝ | ‖x-p.1‖<p.2} :=
    measurableSet_lt (by fun_prop) measurable_snd
  have hw : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (radialGaussianWeight t p.2)) := by
    unfold radialGaussianWeight;fun_prop
  have hH : Measurable H := hw.indicator hset
  have hsection (y : Ambient d) :
      (∫⁻ r in Ioi (0 : ℝ),H (y,r))=ENNReal.ofReal (Real.exp (-‖x-y‖^2/(4*t))) := by
    change (∫⁻ r in Ioi (0 : ℝ),(Ioi ‖x-y‖).indicator
      (fun r => ENNReal.ofReal (radialGaussianWeight t r)) r)=_
    rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (show Ioi ‖x-y‖⊆Ioi (0 : ℝ) from fun r hr => (norm_nonneg _).trans_lt hr)]
    exact radialGaussian_lintegral ht (norm_nonneg _)
  calc
    _ = ∫⁻ y,(∫⁻ r in Ioi (0 : ℝ),H (y,r)) ∂μ :=
      lintegral_congr_ae (ae_of_all _ (fun y => (hsection y).symm))
    _ = ∫⁻ r in Ioi (0 : ℝ),∫⁻ y,H (y,r) ∂μ := lintegral_lintegral_swap hH.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun r => by
        have hs : {y : Ambient d | ‖x-y‖<r}=Metric.ball x r := by
          ext y
          change ‖x-y‖<r ↔ dist y x<r
          rw [dist_eq_norm,norm_sub_rev]
        change (∫⁻ y,({y : Ambient d | ‖x-y‖<r}).indicator
          (fun _ => ENNReal.ofReal (radialGaussianWeight t r)) y ∂μ)=_
        rw [hs,lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]

theorem ofReal_density_eq_ball_integral (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    ENNReal.ofReal (density d μ t x)=
      ENNReal.ofReal ((4*Real.pi*t)^(-(d : ℝ)/2))*
        (∫⁻ r in Ioi (0 : ℝ),ENNReal.ofReal (radialGaussianWeight t r)*μ (Metric.ball x r)) := by
  rw [ofReal_density d μ ht x]
  simp_rw [kernel,ENNReal.ofReal_mul (by positivity : 0≤(4*Real.pi*t)^(-(d : ℝ)/2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,gaussian_source_lintegral_ball d μ ht x]

end HarmonicMeasure.Heat

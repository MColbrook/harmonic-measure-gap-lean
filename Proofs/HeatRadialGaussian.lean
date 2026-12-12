module

public import EuclideanHeatKernel
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section


/-! The genuine decreasing Gaussian is the positive radial-tail integral
of its derivative. Both the real and extended integral identities include
radius0, so no atom or pole is discarded. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

def radialGaussianWeight (t r : ℝ) : ℝ := (r/(2*t))*Real.exp (-r^2/(4*t))

theorem radialGaussian_primitive {t : ℝ} (ht : 0<t) (r : ℝ) :
    HasDerivAt (fun a : ℝ => -Real.exp (-a^2/(4*t))) (radialGaussianWeight t r) r := by
  have hh := ((((hasDerivAt_id r).pow 2).neg.div_const (4*t)).exp).neg
  convert! hh using 1 <;>
    simp only [Pi.neg_apply,Pi.pow_apply,id_eq,radialGaussianWeight,Nat.cast_ofNat,
      Nat.reduceSub,pow_one,mul_one] <;> ring

theorem radialGaussian_primitive_tendsto {t : ℝ} (ht : 0<t) :
    Tendsto (fun r : ℝ => -Real.exp (-r^2/(4*t))) atTop (𝓝 0) := by
  have harg : Tendsto (fun r : ℝ => r^2/(4*t)) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ)≠0)).atTop_div_const (by positivity)
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg).neg
  simpa only [neg_div,neg_zero,Function.comp_def] using he

theorem radialGaussian_integral {t r : ℝ} (ht : 0<t) (hr : 0≤r) :
    IntegrableOn (radialGaussianWeight t) (Ioi r) ∧
      (∫ a in Ioi r,radialGaussianWeight t a)=Real.exp (-r^2/(4*t)) := by
  have hder : ∀ a∈Ici r,HasDerivAt (fun b : ℝ => -Real.exp (-b^2/(4*t)))
      (radialGaussianWeight t a) a := fun a _ => radialGaussian_primitive ht a
  have hnonneg : ∀ a∈Ioi r,0≤radialGaussianWeight t a := fun a ha =>
    mul_nonneg (div_nonneg ((hr.trans ha.le)) (by positivity)) (Real.exp_pos _).le
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hnonneg (radialGaussian_primitive_tendsto ht),?_⟩
  simpa only [zero_sub,neg_neg] using integral_Ioi_of_hasDerivAt_of_nonneg' hder hnonneg
    (radialGaussian_primitive_tendsto ht)

theorem radialGaussian_lintegral {t r : ℝ} (ht : 0<t) (hr : 0≤r) :
    (∫⁻ a in Ioi r,ENNReal.ofReal (radialGaussianWeight t a))=
      ENNReal.ofReal (Real.exp (-r^2/(4*t))) := by
  rw [←(radialGaussian_integral ht hr).2]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (radialGaussian_integral ht hr).1
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  exact mul_nonneg (div_nonneg (hr.trans ha.le) (by positivity)) (Real.exp_pos _).le

end HarmonicMeasure.Heat

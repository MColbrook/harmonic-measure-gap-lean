module

public import HeatBallIntegral
public import Mathlib.MeasureTheory.Integral.Gamma

@[expose] public section


/-! Actual radial Gaussian moments and the heat-density upper bound from
literal all-radius ball growth. Gamma evaluation reuses Mathlib's kernel
proof. The exact exponent and all dimensional factors are retained. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem radialGaussian_moment_point {t s r : ℝ} (hr : 0<r) :
    radialGaussianWeight t r*r^s=
      (1/(2*t))*(r^(s+1)*Real.exp (-(1/(4*t))*r^2)) := by
  unfold radialGaussianWeight
  rw [Real.rpow_add hr,Real.rpow_one]
  rw [show -r^2/(4*t)= -(1/(4*t))*r^2 by ring]
  ring

theorem radialGaussian_moment_integrable {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    IntegrableOn (fun r => radialGaussianWeight t r*r^s) (Ioi (0 : ℝ)) := by
  have hbase := integrableOn_rpow_mul_exp_neg_mul_sq
    (by positivity : 0<(1 : ℝ)/(4*t)) (by linarith : -1<s+1)
  apply (hbase.const_mul (1/(2*t))).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0<r at hr
  exact (radialGaussian_moment_point hr).symm

theorem radialGaussian_moment_integral {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    (∫ r in Ioi (0 : ℝ),radialGaussianWeight t r*r^s)=
      (4*t)^(s/2)*Real.Gamma (s/2+1) := by
  have heval := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s+1) (b := 1/(4*t))
    (by norm_num) (by linarith) (by positivity)
  simp only [Real.rpow_two] at heval
  have hinv : ((1 : ℝ)/(4*t))^(-((s+1)+1)/2)=(4*t)^(((s+1)+1)/2) := by
    rw [one_div,←Real.rpow_neg_one,←Real.rpow_mul (by positivity : 0≤4*t)]
    congr 1
    ring
  calc
    _ = (1/(2*t))*(∫ r in Ioi (0 : ℝ),r^(s+1)*Real.exp (-(1/(4*t))*r^2)) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => radialGaussian_moment_point hr)
    _ = (1/(2*t))*(((1 : ℝ)/(4*t))^(-((s+1)+1)/2)*(1/2)*Real.Gamma (((s+1)+1)/2)) := by rw [heval]
    _ = _ := by
      rw [hinv,show ((s+1)+1)/2=s/2+1 by ring,
        Real.rpow_add (by positivity : 0<4*t),Real.rpow_one]
      field_simp
      <;>ring

theorem radialGaussian_moment_lintegral {t s : ℝ} (ht : 0<t) (hs : 0<s) :
    (∫⁻ r in Ioi (0 : ℝ),ENNReal.ofReal (radialGaussianWeight t r*r^s))=
      ENNReal.ofReal ((4*t)^(s/2)*Real.Gamma (s/2+1)) := by
  rw [←radialGaussian_moment_integral ht hs]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (radialGaussian_moment_integrable ht hs)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  change 0<r at hr
  dsimp [radialGaussianWeight]
  positivity

theorem density_le_of_ball_growth (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t s C : ℝ} (ht : 0<t) (hs : 0<s) (hC : 0≤C) (x : Ambient d)
    (hball : ∀ r : ℝ,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s)) :
    density d μ t x≤C*(4*Real.pi*t)^(-(d : ℝ)/2)*(4*t)^(s/2)*Real.Gamma (s/2+1) := by
  let A : ℝ := (4*Real.pi*t)^(-(d : ℝ)/2)
  let M : ℝ := (4*t)^(s/2)*Real.Gamma (s/2+1)
  have hγ : 0<Real.Gamma (s/2+1) := Real.Gamma_pos_of_pos (by linarith)
  have hA : 0≤A := by dsimp [A];positivity
  have hM : 0≤M := by dsimp [M];positivity
  have hrad : (∫⁻ r in Ioi (0 : ℝ),ENNReal.ofReal (radialGaussianWeight t r)*μ (Metric.ball x r))≤
      ENNReal.ofReal C*ENNReal.ofReal M := by
    calc
      _ ≤ ∫⁻ r in Ioi (0 : ℝ),ENNReal.ofReal (radialGaussianWeight t r)*ENNReal.ofReal (C*r^s) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        change 0<r at hr
        exact mul_le_mul' le_rfl (hball r hr)
      _ = ∫⁻ r in Ioi (0 : ℝ),ENNReal.ofReal C*ENNReal.ofReal (radialGaussianWeight t r*r^s) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        change 0<r at hr
        have hw : 0≤radialGaussianWeight t r := by dsimp [radialGaussianWeight];positivity
        rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_mul hw]
        ac_rfl
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,radialGaussian_moment_lintegral ht hs]
  have he : ENNReal.ofReal (density d μ t x)≤ENNReal.ofReal A*(ENNReal.ofReal C*ENNReal.ofReal M) := by
    rw [ofReal_density_eq_ball_integral d μ ht x]
    exact mul_le_mul' le_rfl hrad
  have hfin : ENNReal.ofReal A*(ENNReal.ofReal C*ENNReal.ofReal M)≠∞ := by finiteness
  have hr := ENNReal.toReal_mono hfin he
  have hdens : 0≤density d μ t x := integral_nonneg (fun y => (kernel_pos d ht (x-y)).le)
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hdens,ENNReal.toReal_ofReal hA,
    ENNReal.toReal_ofReal hC,ENNReal.toReal_ofReal hM] at hr
  dsimp [A,M] at hr
  convert hr using 1 <;> ring

end HarmonicMeasure.Heat

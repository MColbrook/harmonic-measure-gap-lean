module

public import HeatGradientRadialScale
public import HeatTailSmooth
public import HeatNewtonianNormalization

@[expose] public section


/-! Literal point-source gradient coefficient and its large-radius limit.
The defining time integral is identified with the actual compactified parameter
measure; neither the limit nor its Gamma constant is an input. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction HarmonicMeasure.Potential

def regularizedGradientScalar (d : ℕ) (τ r : ℝ) : ℝ :=
  (-((4*Real.pi)^(-(d : ℝ)/2))/2)*
    ∫ t in Ioi τ,gradientRadialProfile ((d : ℝ)/2) r t

theorem inverseHeatTime_gradientScalar (d : ℕ) {τ : ℝ} (hτ : 0<τ) (r : ℝ) :
    (∫ u, -(u/2)*((4*Real.pi)^(-(d : ℝ)/2)*Real.exp (-u*r^2/4))
      ∂inverseHeatTimeTailMeasure d τ)=regularizedGradientScalar d τ r := by
  have hF : Continuous (fun u : ℝ =>
      -(u/2)*((4*Real.pi)^(-(d : ℝ)/2)*Real.exp (-u*r^2/4))) := by fun_prop
  unfold inverseHeatTimeTailMeasure
  rw [integral_map measurable_inv.aemeasurable hF.aestronglyMeasurable]
  unfold heatTimeTailMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold regularizedGradientScalar
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := hτ.trans ht
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg ht0.le _),smul_eq_mul]
  have hp : t^(-(d : ℝ)/2)*t⁻¹=t^(-((d : ℝ)/2)-1) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add ht0]
    congr 1
    ring
  have he : -t⁻¹*r^2/4=-(r^2/4)/t := by ring
  unfold gradientRadialProfile
  rw [he]
  calc
    _ = (-((4*Real.pi)^(-(d : ℝ)/2))/2)*
        (t^(-(d : ℝ)/2)*t⁻¹)*Real.exp (-(r^2/4)/t) := by ring
    _ = _ := by rw [hp];ring

theorem norm_square_rpow_half_dimension (d : ℕ) {r : ℝ} (hr : 0≤r) :
    (r^2)^((d : ℝ)/2)=r^d := by
  calc
    _ = (r^(2 : ℝ))^((d : ℝ)/2) := by rw [Real.rpow_two]
    _ = r^((2 : ℝ)*((d : ℝ)/2)) := (Real.rpow_mul hr _ _).symm
    _ = r^(d : ℝ) := by congr 1;ring
    _ = r^d := Real.rpow_natCast r d

theorem regularizedGradientScalar_limit (d : ℕ) (hd : 3≤d) {τ : ℝ} (hτ : 0≤τ) :
    Tendsto (fun r : ℝ => r^d*regularizedGradientScalar d τ r) atTop
      (𝓝 ((-((4*Real.pi)^(-(d : ℝ)/2))/2)*
        (((1 : ℝ)/4)^(-((d : ℝ)/2))*Real.Gamma ((d : ℝ)/2)))) := by
  have hdR : (0 : ℝ)<(d : ℝ)/2 := by
    have h : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have h := (gradientRadialProfile_limit ((d : ℝ)/2) hdR hτ).const_mul
    (-((4*Real.pi)^(-(d : ℝ)/2))/2)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [norm_square_rpow_half_dimension d hr.le]
  unfold regularizedGradientScalar
  ring

theorem regularizedGradientScalar_continuous (d : ℕ) (hd : 3≤d)
    {τ : ℝ} (hτ : 0<τ) : Continuous (regularizedGradientScalar d τ) := by
  let ν := inverseHeatTimeTailMeasure d τ
  let _ := isFinite_inverseHeatTimeTailMeasure d hd hτ
  have hν : ν (Icc (0 : ℝ) τ⁻¹)ᶜ=0 :=
    ae_iff.mp (inverseHeatTimeTailMeasure_ae_mem d hτ)
  have he : regularizedGradientScalar d τ=(fun r : ℝ =>
      ∫ u, -(u/2)*((4*Real.pi)^(-(d : ℝ)/2)*Real.exp (-u*r^2/4)) ∂ν) :=
    funext (fun r => (inverseHeatTime_gradientScalar d hτ r).symm)
  rw [he]
  exact HarmonicMeasure.continuous_integral_of_compact_carried
    (F := fun p : ℝ × ℝ => -(p.2/2)*
      ((4*Real.pi)^(-(d : ℝ)/2)*Real.exp (-p.2*p.1^2/4)))
    ν (Icc (0 : ℝ) τ⁻¹) isCompact_Icc hν (by fun_prop)

end HarmonicMeasure.Heat

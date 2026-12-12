module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section


/-!
The radial time integral in the regularised point-source gradient. The calculation uses `HeatGammaIntegral` and Mathlib's gamma integral, due to Xavier Roblot and contributors.
-/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace HarmonicMeasure.Heat

def gradientRadialProfile (a r t : ℝ) : ℝ :=
  t ^ (-a-1) * Real.exp (-(r^2/4)/t)

theorem gradientRadialProfile_integral (a : ℝ) (ha : 0<a) {r : ℝ} (hr : 0<r) :
    (∫ t in Ioi (0 : ℝ),gradientRadialProfile a r t)=
      (r^2/4)^(-a)*Real.Gamma a := by
  let b : ℝ := r^2/4
  have hb : 0<b := by dsimp [b];positivity
  have htrans (u : ℝ) (hu : 0<u) :
      (|(-1 : ℝ)| *u^((-1 : ℝ)-1)) • gradientRadialProfile a r (u^(-1 : ℝ)) =
        u^(a-1)*Real.exp (-b*u) := by
    have hinvpow : (u⁻¹)^(-a-1)=u^(a+1) := by
      rw [←Real.rpow_neg_one,←Real.rpow_mul hu.le]
      congr 1
      ring
    have he : -(r^2/4)/u⁻¹= -b*u := by
      dsimp [b]
      field_simp
    have hp : u^(-2 : ℝ)*u^(a+1)=u^(a-1) := by
      rw [←Real.rpow_add hu]
      congr 1
      ring
    unfold gradientRadialProfile
    norm_num only [abs_neg,abs_one,one_mul,smul_eq_mul,show (-1 : ℝ)-1= -2 by norm_num]
    rw [Real.rpow_neg_one,hinvpow,he]
    calc
      _ = (u^(-2 : ℝ)*u^(a+1))*Real.exp (-b*u) := by ring
      _ = _ := by rw [hp]
  calc
    _ = ∫ u in Ioi (0 : ℝ),(|(-1 : ℝ)| *u^((-1 : ℝ)-1)) •
        gradientRadialProfile a r (u^(-1 : ℝ)) :=
      (integral_comp_rpow_Ioi _ (by norm_num : (-1 : ℝ)≠0)).symm
    _ = ∫ u in Ioi (0 : ℝ),u^(a-1)*Real.exp (-b*u) :=
      setIntegral_congr_fun measurableSet_Ioi (fun u hu => htrans u hu)
    _ = _ := by
      have h := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=a-1) (b:=b)
        (by norm_num) (by linarith) hb
      simpa only [Real.rpow_one,div_one,one_div_one,mul_one,sub_add_cancel] using h

theorem gradientRadialProfile_integrable (a : ℝ) (ha : 0<a) {r : ℝ} (hr : 0<r) :
    IntegrableOn (gradientRadialProfile a r) (Ioi (0 : ℝ)) := by
  have hp : 0<(r^2/4)^(-a)*Real.Gamma a :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos ha)
  by_contra hn
  have hz := integral_undef hn
  rw [gradientRadialProfile_integral a ha hr] at hz
  exact hp.ne' hz

end HarmonicMeasure.Heat

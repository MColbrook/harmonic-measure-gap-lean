module

public import EuclideanHeatKernel
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section


/-! Literal integral of the normalized heat kernel in time, away from the pole.
The inverse-power substitution and Gamma evaluation reuse Mathlib's kernel
proofs (Xavier Roblot et al.). Integrability is established as a conclusion. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction
open scoped Topology
namespace HarmonicMeasure.Heat

theorem kernel_time_integral_gamma (d : ℕ) (hd : 3≤d) (x : Ambient d) (hx : x≠0) :
    (∫ t in Ioi (0 : ℝ),kernel d t x)=
      (4*Real.pi)^(-((d : ℝ)/2))*(‖x‖^2/4)^(1-(d : ℝ)/2)*Real.Gamma ((d : ℝ)/2-1) := by
  let D : ℝ := (d : ℝ)/2
  let b : ℝ := ‖x‖^2/4
  let A : ℝ := (4*Real.pi)^(-D)
  have hD : 1<D := by
    dsimp [D]
    have hdc : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hb : 0<b := by dsimp [b];exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by norm_num)
  have hneg : -(d : ℝ)/2= -D := by dsimp [D];ring
  have htrans (u : ℝ) (hu : 0<u) :
      (|(-1 : ℝ)| * u^((-1 : ℝ)-1)) • kernel d (u^(-1 : ℝ)) x=
        A*(u^(D-2)*Real.exp (-b*u)) := by
    have hinvpow : (u⁻¹)^(-D)=u^D := by
      rw [←Real.rpow_neg_one,←Real.rpow_mul hu.le]
      congr 1
      ring
    have hT : (4*Real.pi*(u^(-1 : ℝ)))^(-D)=A*u^D := by
      rw [Real.rpow_neg_one,Real.mul_rpow (by positivity) (by positivity),hinvpow]
    have he : -‖x‖^2/(4*(u^(-1 : ℝ)))= -b*u := by
      rw [Real.rpow_neg_one]
      dsimp [b]
      field_simp
      <;> ring
    have hp : u^(-2 : ℝ)*u^D=u^(D-2) := by
      rw [←Real.rpow_add hu]
      congr 1
      ring
    unfold kernel
    rw [hneg]
    norm_num only [abs_neg,abs_one,one_mul,smul_eq_mul,show (-1 : ℝ)-1= -2 by norm_num]
    rw [hT,he]
    calc
      _ = A*(u^(-2 : ℝ)*u^D)*Real.exp (-b*u) := by ring
      _ = _ := by rw [hp];ring
  have hg : (∫ u in Ioi (0 : ℝ),u^(D-2)*Real.exp (-b*u))=
      b^(1-D)*Real.Gamma (D-1) := by
    have hh := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := D-2) (b := b)
      (by norm_num) (by linarith) hb
    simpa only [Real.rpow_one,div_one,one_div_one,mul_one,
      show D-2+1=D-1 by ring,show -(D-1)=1-D by ring] using hh
  change (∫ t in Ioi (0 : ℝ),kernel d t x)=A*b^(1-D)*Real.Gamma (D-1)
  calc
    _ = ∫ u in Ioi (0 : ℝ),(|(-1 : ℝ)| * u^((-1 : ℝ)-1)) • kernel d (u^(-1 : ℝ)) x :=
      (integral_comp_rpow_Ioi (fun t => kernel d t x) (by norm_num : (-1 : ℝ)≠0)).symm
    _ = A*(∫ u in Ioi (0 : ℝ),u^(D-2)*Real.exp (-b*u)) := by
      rw [←integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => htrans u hu)
    _ = _ := by rw [hg];ring

theorem kernel_time_integrable (d : ℕ) (hd : 3≤d) (x : Ambient d) (hx : x≠0) :
    IntegrableOn (fun t => kernel d t x) (Ioi (0 : ℝ)) := by
  have hD : 0<(d : ℝ)/2-1 := by
    have hdc : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hb : 0<‖x‖^2/4 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by norm_num)
  have hpos : 0<(4*Real.pi)^(-((d : ℝ)/2))*(‖x‖^2/4)^(1-(d : ℝ)/2)*Real.Gamma ((d : ℝ)/2-1) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hb _)) (Real.Gamma_pos_of_pos hD)
  by_contra hn
  have hz := integral_undef hn
  rw [kernel_time_integral_gamma d hd x hx] at hz
  exact hpos.ne' hz

theorem lintegral_kernel_time_gamma (d : ℕ) (hd : 3≤d) (x : Ambient d) (hx : x≠0) :
    (∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (kernel d t x))=
      ENNReal.ofReal ((4*Real.pi)^(-((d : ℝ)/2))*(‖x‖^2/4)^(1-(d : ℝ)/2)*Real.Gamma ((d : ℝ)/2-1)) := by
  rw [←kernel_time_integral_gamma d hd x hx]
  symm
  apply ofReal_integral_eq_lintegral_ofReal (kernel_time_integrable d hd x hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (kernel_pos d ht x).le

end HarmonicMeasure.Heat

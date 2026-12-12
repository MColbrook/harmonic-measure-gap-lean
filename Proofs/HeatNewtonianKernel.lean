module

public import HeatGammaIntegral
public import HeatNewtonianNormalization
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-! The literal normalized Newtonian kernel is the positive-time integral of
the actual exp(tΔ) kernel, including the infinite diagonal. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem heatGamma_factor (D r : ℝ) (hr : 0<r) :
    (4*Real.pi)^(-D)*(r^2/4)^(1-D)=r^(2-2*D)/(4*Real.pi^D) := by
  have hn : (r^2)^(1-D)=r^(2-2*D) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]
    congr 1
    ring
  have h4 : (4 : ℝ)^(-D)/(4 : ℝ)^(1-D)=1/4 := by
    rw [←Real.rpow_sub (by norm_num : (0 : ℝ)<4),show -D-(1-D)=(-1 : ℝ) by ring]
    norm_num
  rw [Real.mul_rpow (by norm_num : (0 : ℝ)≤4) Real.pi_pos.le,
    Real.div_rpow (sq_nonneg r) (by norm_num : (0 : ℝ)≤4),hn]
  calc
    _ = ((4 : ℝ)^(-D)/(4 : ℝ)^(1-D))*r^(2-2*D)*Real.pi^(-D) := by ring
    _ = _ := by rw [h4,Real.rpow_neg Real.pi_pos.le];ring

theorem kernel_time_integral_newtonian (d : ℕ) (hd : 3≤d) (x : Ambient d) (hx : x≠0) :
    (∫ t in Ioi (0 : ℝ),kernel d t x)=(newtonianCoefficient d).toReal*‖x‖^(2-(d : ℝ)) := by
  rw [kernel_time_integral_gamma d hd x hx,
    heatGamma_factor _ _ (norm_pos_iff.mpr hx),newtonianCoefficient_toReal_gamma d hd]
  rw [show 2-2*((d : ℝ)/2)=2-(d : ℝ) by ring]
  ring

theorem lintegral_kernel_time_offpole (d : ℕ) (hd : 3≤d) (x : Ambient d) (hx : x≠0) :
    (∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (kernel d t x))=newtonianKernel d x 0 := by
  have hk : newtonianKernel d x 0≠∞ := by
    rw [newtonianKernel_eq,sub_zero,div_eq_mul_inv]
    exact ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr hx)).ne'))
  rw [←ofReal_integral_eq_lintegral_ofReal (kernel_time_integrable d hd x hx)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact (kernel_pos d ht x).le)]
  rw [kernel_time_integral_newtonian d hd x hx]
  rw [←ENNReal.ofReal_toReal hk]
  congr 1
  have he : 2-(d : ℝ)= -((d-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 2≤d by omega)]
    norm_num
  rw [newtonianKernel_eq]
  simp only [sub_zero,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [he,Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
  ring

/-- The diagonal integral really diverges. No value-zero convention from the
real Bochner representative is used to replace the singular kernel. -/
theorem lintegral_kernel_time_pole (d : ℕ) :
    (∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (kernel d t (0 : Ambient d)))=∞ := by
  let A : ℝ := (4*Real.pi)^(-(d : ℝ)/2)
  have hA : 0<A := Real.rpow_pos_of_pos (by positivity) _
  have heq : (fun t : ℝ => kernel d t (0 : Ambient d)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t => A*t^(-(d : ℝ)/2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [kernel,norm_zero,zero_pow (by norm_num : (2 : ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
    exact Real.mul_rpow (by positivity) ht.le
  have hm : Measurable (fun t : ℝ => kernel d t (0 : Ambient d)) := by unfold kernel;fun_prop
  have hn : 0≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => kernel d t (0 : Ambient d)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (kernel_pos d ht 0).le
  by_contra htop
  have hInt : IntegrableOn (fun t => kernel d t (0 : Ambient d)) (Ioi (0 : ℝ)) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr htop)⟩
  have hscaled := (hInt.congr heq).const_mul A⁻¹
  have hp : IntegrableOn (fun t : ℝ => t^(-(d : ℝ)/2)) (Ioi (0 : ℝ)) := by
    change Integrable (fun t : ℝ => t^(-(d : ℝ)/2)) (volume.restrict (Ioi (0 : ℝ)))
    exact hscaled.congr (ae_of_all _ fun t => by
      change A⁻¹*(A*t^(-(d : ℝ)/2))=t^(-(d : ℝ)/2)
      rw [←mul_assoc,inv_mul_cancel₀ hA.ne',one_mul])
  exact not_integrableOn_Ioi_rpow (-(d : ℝ)/2) hp

theorem newtonianKernel_eq_lintegral_heat (d : ℕ) (hd : 3≤d) (x y : Ambient d) :
    newtonianKernel d x y=(∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (kernel d t (x-y))) := by
  by_cases hxy : x=y
  · subst y
    rw [sub_self,lintegral_kernel_time_pole,newtonianKernel_eq,sub_self,norm_zero,
      ENNReal.ofReal_zero,zero_pow (show d-2≠0 by omega)]
    exact ENNReal.div_zero (newtonianCoefficient_pos d).ne'
  · rw [lintegral_kernel_time_offpole d hd (x-y) (sub_ne_zero.mpr hxy),
      newtonianKernel_eq,newtonianKernel_eq,sub_zero]

end HarmonicMeasure.Heat

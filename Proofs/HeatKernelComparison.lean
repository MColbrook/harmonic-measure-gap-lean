module

public import EuclideanHeatKernel

@[expose] public section


/-! Actual translated heat-kernel domination, used at y+sqrt(2)ρz in the
localized heat estimates. The constant and the doubled time are explicit. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_shift_square_lower (a b : E) :
    ‖a‖^2≤2*‖a+b‖^2+2*‖b‖^2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_add_sq_real a ((2 : ℝ) • b)
  simp only [real_inner_smul_right,norm_smul,Real.norm_eq_abs] at h2
  norm_num at h2
  nlinarith [sq_nonneg ‖a+(2 : ℝ) • b‖]

theorem kernel_prefactor_double (d : ℕ) {t : ℝ} (ht : 0<t) :
    (4*Real.pi*t)^(-(d : ℝ)/2)=
      (2 : ℝ)^((d : ℝ)/2)*(4*Real.pi*(2*t))^(-(d : ℝ)/2) := by
  have he : 4*Real.pi*(2*t)=2*(4*Real.pi*t) := by ring
  rw [he,Real.mul_rpow (by norm_num : (0 : ℝ)≤2) (by positivity)]
  rw [←mul_assoc,←Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  rw [show (d : ℝ)/2+(-(d : ℝ)/2)=0 by ring,Real.rpow_zero,one_mul]

theorem kernel_le_prefactor (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    kernel d t x≤(4*Real.pi*t)^(-(d : ℝ)/2) := by
  unfold kernel
  have he : Real.exp (-‖x‖^2/(4*t))≤1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖x‖]) (by positivity))
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (mul_one _)

/-- The domination is valid for every pair of actual Euclidean vectors,
not merely outside the source or away from its critical set. -/
theorem kernel_shift_le_double (d : ℕ) {t : ℝ} (ht : 0<t) (a b : Ambient d) :
    kernel d t (a+b)≤(2 : ℝ)^((d : ℝ)/2)*Real.exp (‖b‖^2/(4*t))*kernel d (2*t) a := by
  have hq := norm_shift_square_lower a b
  have hexp : -‖a+b‖^2/(4*t)≤‖b‖^2/(4*t)-‖a‖^2/(8*t) := by
    have hl : -‖a+b‖^2/(4*t)=(-2*‖a+b‖^2)/(8*t) := by ring
    have hr : ‖b‖^2/(4*t)-‖a‖^2/(8*t)=(2*‖b‖^2-‖a‖^2)/(8*t) := by ring
    rw [hl,hr]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he := Real.exp_le_exp.mpr hexp
  unfold kernel
  rw [kernel_prefactor_double d ht]
  calc
    _≤((2 : ℝ)^((d : ℝ)/2)*(4*Real.pi*(2*t))^(-(d : ℝ)/2))*
        Real.exp (‖b‖^2/(4*t)-‖a‖^2/(8*t)) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [show ‖b‖^2/(4*t)-‖a‖^2/(8*t)=‖b‖^2/(4*t)+(-‖a‖^2/(4*(2*t))) by ring,Real.exp_add]
      ring

/-- The paper's exact translated scale and a constant depending only on d,z. -/
theorem kernel_mark_translation_bound (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    (y z w : Ambient d) :
    kernel d (ρ^2) (y+(Real.sqrt 2*ρ) • z-w)≤
      ((2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2))*kernel d (2*ρ^2) (y-w) := by
  have hb : ‖(Real.sqrt 2*ρ) • z‖^2/(4*ρ^2)=‖z‖^2/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<Real.sqrt 2*ρ),mul_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)]
    field_simp
    <;> ring
  have hh := kernel_shift_le_double d (sq_pos_of_pos hρ) (y-w) ((Real.sqrt 2*ρ) • z)
  rw [hb] at hh
  convert hh using 1
  congr 1
  abel

end HarmonicMeasure.Heat

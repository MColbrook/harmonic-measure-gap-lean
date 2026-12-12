module

public import HeatKernelComparison

@[expose] public section


/-! Explicit spatial and scale bounds for the actual Gaussian gradient.
The bound has the manuscript's doubled time and the precise 1/rho scale;
its harmless constant is explicit and depends only on dimension and z. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology InnerProductSpace
namespace HarmonicMeasure.Heat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem norm_shift_square_lower_three (a b : E) :
    ‖a‖^2≤(3/2 : ℝ)*‖a+b‖^2+3*‖b‖^2 := by
  have h1 := norm_add_sq_real a b
  have h2 := norm_add_sq_real a ((3 : ℝ) • b)
  simp only [real_inner_smul_right,norm_smul,Real.norm_eq_abs] at h2
  norm_num at h2
  nlinarith [sq_nonneg ‖a+(3 : ℝ) • b‖]

theorem mul_exp_neg_square_le_one (r : ℝ) : r*Real.exp (-(r^2))≤1 := by
  have h := Real.add_one_le_exp (r^2)
  have hr : r≤Real.exp (r^2) := le_trans (by nlinarith [sq_nonneg (r-1/2)]) h
  have hh := mul_le_mul_of_nonneg_right hr (Real.exp_pos (-(r^2))).le
  simpa only [←Real.exp_add,add_neg_cancel,Real.exp_zero] using hh

theorem mul_exp_neg_div_le_sqrt (r : ℝ) {A : ℝ} (hA : 0<A) :
    r*Real.exp (-(r^2)/A)≤Real.sqrt A := by
  have hs : 0<Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsq : (r/Real.sqrt A)^2=r^2/A := by rw [div_pow,Real.sq_sqrt hA.le]
  have hh := mul_exp_neg_square_le_one (r/Real.sqrt A)
  rw [hsq,←neg_div] at hh
  calc
    _ = Real.sqrt A*((r/Real.sqrt A)*Real.exp (-(r^2)/A)) := by field_simp
    _ ≤ Real.sqrt A*1 := mul_le_mul_of_nonneg_left hh hs.le
    _ = _ := mul_one _

theorem kernel_gradient_norm (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    ‖gradient (kernel d t) x‖=(1/(2*t))*kernel d t x*‖x‖ := by
  rw [kernel_gradient,norm_smul,Real.norm_eq_abs,abs_mul,abs_neg,
    abs_of_pos (by positivity : 0<(1 : ℝ)/(2*t)),abs_of_pos (kernel_pos d ht x)]

theorem kernel_gradient_shift_le_double (d : ℕ) {t : ℝ} (ht : 0<t) (a b : Ambient d) :
    ‖gradient (kernel d t) (a+b)‖≤
      (Real.sqrt (16*t)/(2*t))*(2 : ℝ)^((d : ℝ)/2)*
        Real.exp (3*‖b‖^2/(8*t))*kernel d (2*t) a := by
  have hq := norm_shift_square_lower_three a b
  have hexp : -‖a+b‖^2/(4*t)≤
      -‖a+b‖^2/(16*t)+3*‖b‖^2/(8*t)-‖a‖^2/(8*t) := by
    have hl : -‖a+b‖^2/(4*t)=(-4*‖a+b‖^2)/(16*t) := by ring
    have hr : -‖a+b‖^2/(16*t)+3*‖b‖^2/(8*t)-‖a‖^2/(8*t)=
        (-‖a+b‖^2+6*‖b‖^2-2*‖a‖^2)/(16*t) := by ring
    rw [hl,hr]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he := Real.exp_le_exp.mpr hexp
  have hpoly := mul_exp_neg_div_le_sqrt ‖a+b‖ (by positivity : 0<16*t)
  have hbound : ‖a+b‖*Real.exp (-‖a+b‖^2/(4*t))≤
      Real.sqrt (16*t)*Real.exp (3*‖b‖^2/(8*t))*Real.exp (-‖a‖^2/(8*t)) := by
    calc
      _≤‖a+b‖*Real.exp (-‖a+b‖^2/(16*t)+3*‖b‖^2/(8*t)-‖a‖^2/(8*t)) :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = (‖a+b‖*Real.exp (-‖a+b‖^2/(16*t)))*
          (Real.exp (3*‖b‖^2/(8*t))*Real.exp (-‖a‖^2/(8*t))) := by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_add]
        ring
      _≤Real.sqrt (16*t)*(Real.exp (3*‖b‖^2/(8*t))*Real.exp (-‖a‖^2/(8*t))) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = _ := by ring
  rw [kernel_gradient_norm d ht]
  unfold kernel
  rw [kernel_prefactor_double d ht,show 4*(2*t)=8*t by ring]
  have hh := mul_le_mul_of_nonneg_left hbound
    (show 0≤(1/(2*t))*((2 : ℝ)^((d : ℝ)/2)*(4*Real.pi*(2*t))^(-(d : ℝ)/2)) by positivity)
  convert hh using 1 <;> ring

theorem kernel_gradient_mark_translation_bound (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    (y z w : Ambient d) :
    ‖gradient (kernel d (ρ^2)) (y+(Real.sqrt 2*ρ) • z-w)‖≤
      (2*(2 : ℝ)^((d : ℝ)/2)*Real.exp (3*‖z‖^2/4)/ρ)*kernel d (2*ρ^2) (y-w) := by
  have hsqrt : Real.sqrt (16*ρ^2)=4*ρ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ)≤16),Real.sqrt_sq hρ.le]
    norm_num
  have hb : 3*‖(Real.sqrt 2*ρ) • z‖^2/(8*ρ^2)=3*‖z‖^2/4 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0<Real.sqrt 2*ρ),mul_pow,mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)]
    field_simp <;> ring
  have hh := kernel_gradient_shift_le_double d (sq_pos_of_pos hρ) (y-w) ((Real.sqrt 2*ρ) • z)
  rw [hsqrt,hb] at hh
  have hvec : (y-w)+(Real.sqrt 2*ρ) • z=y+(Real.sqrt 2*ρ) • z-w := by abel
  rw [hvec] at hh
  convert hh using 1
  field_simp <;> ring

end HarmonicMeasure.Heat

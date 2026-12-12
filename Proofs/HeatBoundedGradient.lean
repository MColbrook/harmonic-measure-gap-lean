module

public import HeatBoundedDifferentiation

@[expose] public section


/-! Integrable actual Gaussian derivative and the translated gradient bound
for a nonnegative bounded datum. These estimates apply to the actual
vacancy datum through the already checked literal convolution identity. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology InnerProductSpace
namespace HarmonicMeasure.Heat

theorem realHeat_derivative_integrable (d : ℕ) {t : ℝ} (ht : 0<t) {F : Ambient d → ℝ}
    (hF : Measurable F) {B : ℝ} (hB0 : 0≤B) (hB : ∀ y,‖F y‖≤B) (x : Ambient d) :
    Integrable (fun y => (F y) • fderiv ℝ (kernel d t) (x-y)) := by
  let C : ℝ := (Real.sqrt (16*t)/(2*t))*(2 : ℝ)^((d : ℝ)/2)
  have hC : 0≤C := by dsimp [C];positivity
  have hmeas : AEStronglyMeasurable
      (fun y => (F y) • fderiv ℝ (kernel d t) (x-y)) volume :=
    hF.aestronglyMeasurable.smul (((kernel_contDiff d t).continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  apply ((kernel_reflected_integrable d (by positivity : 0<2*t) x).const_mul (B*C)).mono' hmeas
  exact ae_of_all _ fun y => by
    change ‖(F y) • fderiv ℝ (kernel d t) (x-y)‖≤(B*C)*kernel d (2*t) (x-y)
    have hk := kernel_gradient_shift_le_double d ht (x-y) 0
    simp only [add_zero,norm_zero,zero_pow (by decide : (2 : ℕ)≠0),mul_zero,zero_div,
      Real.exp_zero,mul_one] at hk
    calc
      _ = ‖F y‖*‖gradient (kernel d t) (x-y)‖ := by rw [norm_smul,kernel_fderiv_norm]
      _ ≤ B*(C*kernel d (2*t) (x-y)) := mul_le_mul (hB y) hk (norm_nonneg _) hB0
      _ = _ := by ring

theorem realHeat_mark_translation_bound (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    {F : Ambient d → ℝ} (hF : Measurable F) (hF0 : ∀ y,0≤F y)
    {B : ℝ} (hB : ∀ y,‖F y‖≤B) (y z : Ambient d) :
    realHeat d (ρ^2) F (y+(Real.sqrt 2*ρ) • z)≤
      ((2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2))*realHeat d (2*ρ^2) F y := by
  have hi := realHeat_integrable d (sq_pos_of_pos hρ) hF hB (y+(Real.sqrt 2*ρ) • z)
  have hj := (realHeat_integrable d (by positivity : 0<2*ρ^2) hF hB y).const_mul
    ((2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2))
  unfold realHeat
  rw [←integral_const_mul]
  apply integral_mono hi hj
  intro w
  have hh := mul_le_mul_of_nonneg_right (kernel_mark_translation_bound d hρ y z w) (hF0 w)
  simpa only [mul_assoc] using hh

theorem realHeat_gradient_mark_translation_bound (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    {F : Ambient d → ℝ} (hF : Measurable F) (hF0 : ∀ y,0≤F y)
    {B : ℝ} (hB0 : 0≤B) (hB : ∀ y,‖F y‖≤B) (y z : Ambient d) :
    ‖gradient (realHeat d (ρ^2) F) (y+(Real.sqrt 2*ρ) • z)‖≤
      (2*(2 : ℝ)^((d : ℝ)/2)*Real.exp (3*‖z‖^2/4)/ρ)*realHeat d (2*ρ^2) F y := by
  let x := y+(Real.sqrt 2*ρ) • z
  let C : ℝ := 2*(2 : ℝ)^((d : ℝ)/2)*Real.exp (3*‖z‖^2/4)/ρ
  have hI := realHeat_derivative_integrable d (sq_pos_of_pos hρ) hF hB0 hB x
  have hJ := (realHeat_integrable d (by positivity : 0<2*ρ^2) hF hB y).const_mul C
  have hder := realHeat_hasFDerivAt d (sq_pos_of_pos hρ) hF hB0 hB x
  have hnorm : ‖gradient (realHeat d (ρ^2) F) x‖=
      ‖∫ w,(F w) • fderiv ℝ (kernel d (ρ^2)) (x-w)‖ := by
    unfold gradient
    rw [hder.fderiv,LinearIsometryEquiv.norm_map]
  rw [hnorm]
  calc
    _≤∫ w,‖(F w) • fderiv ℝ (kernel d (ρ^2)) (x-w)‖ := norm_integral_le_integral_norm _
    _≤∫ w,C*(kernel d (2*ρ^2) (y-w)*F w) := by
      apply integral_mono hI.norm hJ
      intro w
      change ‖(F w) • fderiv ℝ (kernel d (ρ^2)) (x-w)‖≤C*(kernel d (2*ρ^2) (y-w)*F w)
      rw [norm_smul,kernel_fderiv_norm,Real.norm_eq_abs,abs_of_nonneg (hF0 w)]
      have hh := mul_le_mul_of_nonneg_left
        (kernel_gradient_mark_translation_bound d hρ y z w) (hF0 w)
      change F w*‖gradient (kernel d (ρ^2)) (x-w)‖≤C*(kernel d (2*ρ^2) (y-w)*F w)
      exact hh.trans_eq (by ring)
    _ = _ := by rw [integral_const_mul];rfl

theorem realHeat_le_bound (d : ℕ) {t : ℝ} (ht : 0<t)
    {F : Ambient d → ℝ} (hF : Measurable F) {B : ℝ}
    (hB : ∀ y,‖F y‖≤B) (x : Ambient d) : realHeat d t F x≤B := by
  calc
    _≤∫ y,kernel d t (x-y)*B := integral_mono (realHeat_integrable d ht hF hB x)
      ((kernel_reflected_integrable d ht x).mul_const B)
      (fun y => mul_le_mul_of_nonneg_left ((le_abs_self (F y)).trans (by simpa only [Real.norm_eq_abs] using hB y)) (kernel_pos d ht _).le)
    _ = B := by rw [integral_mul_const,kernel_reflected_integral d ht x,one_mul]

theorem realHeat_gradient_le_scale (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    {F : Ambient d → ℝ} (hF : Measurable F) (hF0 : ∀ y,0≤F y)
    {B : ℝ} (hB0 : 0≤B) (hB : ∀ y,‖F y‖≤B) (y : Ambient d) :
    ‖gradient (realHeat d (ρ^2) F) y‖≤(2*(2 : ℝ)^((d : ℝ)/2)/ρ)*B := by
  have hh := realHeat_gradient_mark_translation_bound d hρ hF hF0 hB0 hB y 0
  simp only [smul_zero,add_zero,norm_zero,zero_pow (by decide : (2 : ℕ)≠0),mul_zero,
    zero_div,Real.exp_zero,mul_one] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (realHeat_le_bound d (by positivity) hF hB y) (by positivity))

end HarmonicMeasure.Heat

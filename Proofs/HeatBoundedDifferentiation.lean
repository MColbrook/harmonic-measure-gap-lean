module

public import HeatRealConvolution
public import HeatGradientBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section


/-! Actual differentiation of the Gaussian convolution of any measurable
bounded datum. The explicit doubled-time Gaussian bound supplies one
integrable dominator on a genuine unit neighbourhood of each evaluation point. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Metric
open HarmonicMeasure.Reduction
open scoped Topology InnerProductSpace
namespace HarmonicMeasure.Heat

def realHeat (d : ℕ) (t : ℝ) (F : Ambient d → ℝ) (x : Ambient d) : ℝ :=
  ∫ y,kernel d t (x-y)*F y

theorem realHeat_integrable (d : ℕ) {t : ℝ} (ht : 0<t) {F : Ambient d → ℝ}
    (hF : Measurable F) {B : ℝ} (hB : ∀ y,‖F y‖≤B) (x : Ambient d) :
    Integrable (fun y => kernel d t (x-y)*F y) :=
  (kernel_reflected_integrable d ht x).mul_bdd hF.aestronglyMeasurable (ae_of_all _ hB)

theorem kernel_fderiv_norm (d : ℕ) (t : ℝ) (x : Ambient d) :
    ‖fderiv ℝ (kernel d t) x‖=‖gradient (kernel d t) x‖ := by
  simp only [gradient,LinearIsometryEquiv.norm_map]

theorem realHeat_hasFDerivAt (d : ℕ) {t : ℝ} (ht : 0<t) {F : Ambient d → ℝ}
    (hF : Measurable F) {B : ℝ} (hB0 : 0≤B) (hB : ∀ y,‖F y‖≤B) (x₀ : Ambient d) :
    HasFDerivAt (realHeat d t F)
      (∫ y,(F y) • fderiv ℝ (kernel d t) (x₀-y)) x₀ := by
  let D : Ambient d → Ambient d → Ambient d →L[ℝ] ℝ :=
    fun x y => (F y) • fderiv ℝ (kernel d t) (x-y)
  let C : ℝ := (Real.sqrt (16*t)/(2*t))*(2 : ℝ)^((d : ℝ)/2)*Real.exp (3/(8*t))
  have hC : 0≤C := by dsimp [C];positivity
  have hDcont : Continuous (fun x : Ambient d => fderiv ℝ (kernel d t) x) :=
    (kernel_contDiff d t).continuous_fderiv (by simp)
  have hDmeas : AEStronglyMeasurable (D x₀) volume :=
    hF.aestronglyMeasurable.smul
      (hDcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hDom : Integrable (fun y => (B*C)*kernel d (2*t) (x₀-y)) :=
    (kernel_reflected_integrable d (by positivity : 0<2*t) x₀).const_mul (B*C)
  have hdiff (y x : Ambient d) : HasFDerivAt (fun z => kernel d t (z-y)*F y) (D x y) x := by
    have hk : HasFDerivAt (fun z => kernel d t (z-y)) (fderiv ℝ (kernel d t) (x-y)) x := by
      have hh := ((kernel_contDiff d t).differentiable (by simp) (x-y)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id,id_eq] using hh
    exact (hk.const_smul (F y)).congr_of_eventuallyEq
      (Eventually.of_forall (fun z => by
        change kernel d t (z-y)*F y=F y*kernel d t (z-y)
        ring))
  have hbound : ∀ᵐ y ∂volume,∀ x∈ball x₀ 1,‖D x y‖≤(B*C)*kernel d (2*t) (x₀-y) := by
    apply ae_of_all
    intro y x hx
    have hxnorm : ‖x-x₀‖≤1 := (by simpa only [mem_ball,dist_eq_norm] using hx : ‖x-x₀‖<1).le
    have hxq : ‖x-x₀‖^2≤1 := by nlinarith [norm_nonneg (x-x₀)]
    have he : Real.exp (3*‖x-x₀‖^2/(8*t))≤Real.exp (3/(8*t)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have hh := kernel_gradient_shift_le_double d ht (x₀-y) (x-x₀)
    have hv : (x₀-y)+(x-x₀)=x-y := by abel
    rw [hv] at hh
    have hg : ‖gradient (kernel d t) (x-y)‖≤C*kernel d (2*t) (x₀-y) := by
      exact hh.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left he (by positivity)) (kernel_pos d (by positivity) _).le)
    calc
      ‖D x y‖=‖F y‖*‖gradient (kernel d t) (x-y)‖ := by
        simp only [D,norm_smul,kernel_fderiv_norm]
      _≤B*(C*kernel d (2*t) (x₀-y)) :=
        mul_le_mul (hB y) hg (norm_nonneg _) hB0
      _ = _ := by ring
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall (fun x => (realHeat_integrable d ht hF hB x).aestronglyMeasurable))
    (realHeat_integrable d ht hF hB x₀) hDmeas hbound hDom
    (ae_of_all _ (fun y x _ => hdiff y x))

end HarmonicMeasure.Heat

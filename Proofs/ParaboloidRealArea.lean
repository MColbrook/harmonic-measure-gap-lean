module

public import ParaboloidDefect
public import ParaboloidTaylor

@[expose] public section


/-! Real weighted-area and integrated Taylor estimates for the actual contact
map. All integrability of the displaced test is derived from its genuine
Taylor remainder and the global squared-gradient integral. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ENNReal ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_real_weighted_area (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (P : ℝ) (hP : 0≤P) (hbound : ∀ x,v x≤P)
    {α : ℝ} (hα : 0<α) (ψ : Ambient d → ℝ) (hψ : Measurable ψ)
    (hψn : ∀ x,0≤ψ x) (hψi : Integrable ψ)
    (hJi : Integrable (fun x => paraboloidJacobian d v α x*ψ (paraboloidMap d v α x))) :
    (∫ x,ψ x)≤∫ x,paraboloidJacobian d v α x*ψ (paraboloidMap d v α x) := by
  have ha := paraboloidDefect_weighted_area d hd v hv hpos hf P hP hbound hα
    (fun x => ENNReal.ofReal (ψ x)) hψ.ennreal_ofReal
  rw [← ofReal_integral_eq_lintegral_ofReal hψi (ae_of_all _ hψn)] at ha
  have hr : (∫⁻ x,ENNReal.ofReal (paraboloidJacobian d v α x)*
      ENNReal.ofReal (ψ (paraboloidMap d v α x)))=
      ENNReal.ofReal (∫ x,paraboloidJacobian d v α x*ψ (paraboloidMap d v α x)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hJi (ae_of_all _ (fun x =>
      mul_nonneg (paraboloidJacobian_bounds d hd v hv hf hα x).1 (hψn _)))]
    apply lintegral_congr
    intro x
    exact (ENNReal.ofReal_mul (paraboloidJacobian_bounds d hd v hv hf hα x).1).symm
  rw [hr] at ha
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun x =>
    mul_nonneg (paraboloidJacobian_bounds d hd v hv hf hα x).1 (hψn _)))).mp ha

theorem integrable_compact_gradient_pairing (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => inner ℝ (gradient ψ x) (gradient v x)) := by
  have hcG : HasCompactSupport (gradient ψ) := by
    unfold gradient
    exact (hcψ.fderiv (𝕜 := ℝ)).comp_left (map_zero _)
  have hcI : HasCompactSupport (fun x => inner ℝ (gradient ψ x) (gradient v x)) := by
    rw [hasCompactSupport_iff_eventuallyEq] at hcG ⊢
    filter_upwards [hcG] with x hx
    simp only [hx,Pi.zero_apply,inner_zero_left]
  exact ((smooth_gradient d ψ hψ).continuous.inner (𝕜 := ℝ)
    (smooth_gradient d v hv).continuous).integrable_of_hasCompactSupport hcI

theorem paraboloid_displaced_test_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hg : Integrable (fun x => ‖gradient v x‖^2))
    (B : ℝ) (hB : ∀ x y,|ψ y-ψ x-fderiv ℝ ψ x (y-x)|≤B*‖y-x‖^2)
    {α : ℝ} (hα : 0<α) : Integrable (fun x => ψ (paraboloidMap d v α x)) := by
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hIi := integrable_compact_gradient_pairing d v ψ hv hψ hcψ
  have hmajor := (hψi.add (hIi.abs.const_mul α⁻¹)).add (hg.const_mul (B/α^2))
  apply hmajor.mono' (hψ.continuous.comp (paraboloidMap_continuous d v hv α)).aestronglyMeasurable
  apply ae_of_all
  intro x
  simp only [Function.comp_def,Pi.add_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (hψn _)]
  have hr := (le_abs_self _).trans (paraboloid_test_taylor_bound d v ψ B hB hα x)
  have hi := mul_le_mul_of_nonneg_left (neg_le_abs (inner ℝ (gradient ψ x) (gradient v x)))
    (inv_nonneg.mpr hα.le)
  change ψ (paraboloidMap d v α x)≤ψ x+α⁻¹*|inner ℝ (gradient ψ x) (gradient v x)|+
    B/α^2*‖gradient v x‖^2
  linarith

end HarmonicMeasure.Contact

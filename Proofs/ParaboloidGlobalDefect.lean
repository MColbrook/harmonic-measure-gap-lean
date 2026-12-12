module

public import ParaboloidCutoffBudget
public import AbsorbedCutoffLimit
public import BoundedBallIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section


/-! Exact global Jacobian defect bound for the actual paraboloid map.
This proves the manuscript's M/α conclusion by squared expanding cutoffs
and actual finite Dirichlet energy. It does not assume a gradient expansion
at infinity or any previously desired defect-integrability conclusion. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_defect_integrable_and_mass_bound (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (hfi : Integrable (hessianTrace v))
    (P : ℝ) (hP : 0≤P) (hbound : ∀ x,v x≤P)
    (hg : Integrable (fun x => ‖gradient v x‖^2)) {α : ℝ} (hα : 0<α) :
    Integrable (paraboloidDefect d v α) ∧
      (∫ x,paraboloidDefect d v α x)≤α⁻¹*(∫ x,hessianTrace v x) := by
  obtain ⟨B,hB,hgrad⟩ := exists_squaredDirichletCutoff_gradient_bound d
  obtain ⟨C,hC,hTaylor⟩ := exists_squaredDirichletCutoff_taylor_bound d
  let E := paraboloidDefect d v α
  let Y : ℝ → ℝ := fun R => ∫ x,E x*squaredDirichletCutoff d R x
  let a : ℝ := α⁻¹*(∫ x,hessianTrace v x)
  let b : ℝ := (B^2/α^2)*(∫ x,‖gradient v x‖^2)
  let c : ℝ := (C/α^2)*(∫ x,‖gradient v x‖^2)
  have he : Measurable E := paraboloidDefect_measurable d v hv hpos α
  have hen (x) : 0≤E x := (paraboloidDefect_bounds d hd v hv hf hα x).1
  have heb (x) : E x≤1 := (paraboloidDefect_bounds d hd v hv hf hα x).2
  have hbudget (R : ℝ) (hR1 : 1<R) : Y R≤a+R⁻¹*Y R+b*R⁻¹+c*(R⁻¹)^2 := by
    have hR : 0<R := lt_trans zero_lt_one hR1
    have hb := paraboloid_squared_cutoff_budget d hd v hv hpos hf hfi P hP hbound hg
      hR hα (inv_pos.mpr hR) hC (hgrad R hR) (hTaylor R hR)
    have heq : (B^2/(R⁻¹*α^2*R^2)+C/(α^2*R^2))*(∫ x,‖gradient v x‖^2)=
        b*R⁻¹+c*(R⁻¹)^2 := by
      dsimp [b,c]
      field_simp
      <;> ring
    rw [heq] at hb
    simpa only [Y,a,E,add_assoc] using hb
  have hballs (n : ℕ) : (∫ x in closedBall (0 : Ambient d) (n : ℝ),E x)≤a := by
    apply absorbed_cutoff_budget_limit (Y := Y) (b := b) (c := c) (R0 := (n : ℝ)) hbudget
    intro R hR
    have hR1 : 1<R := (le_max_left _ _).trans_lt hR
    have hRp : 0<R := lt_trans zero_lt_one hR1
    have hnR : (n : ℝ)≤R := (le_max_right _ _).trans hR.le
    have hψ := squaredDirichletCutoff_contDiff d R
    have hcψ := squaredDirichletCutoff_hasCompactSupport d hRp
    have hψi : Integrable (squaredDirichletCutoff d R) := hψ.continuous.integrable_of_hasCompactSupport hcψ
    have hEiψ : Integrable (fun x => E x*squaredDirichletCutoff d R x) := hψi.bdd_mul
      he.aestronglyMeasurable (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hen x)];exact heb x))
    calc
      _ = ∫ x in closedBall (0 : Ambient d) (n : ℝ),E x*squaredDirichletCutoff d R x := by
        apply setIntegral_congr_fun isClosed_closedBall.measurableSet
        intro x hx
        have hxR : ‖x‖≤R := (show ‖x‖≤(n : ℝ) by simpa only [mem_closedBall,dist_zero_right] using hx).trans hnR
        change E x=E x*squaredDirichletCutoff d R x
        rw [squaredDirichletCutoff_eq_one d hRp hxR,mul_one]
      _≤Y R := setIntegral_le_integral hEiψ (ae_of_all _ (fun x =>
        mul_nonneg (hen x) (squaredDirichletCutoff_bounds d R x).1))
  exact integrable_of_uniform_closedBall_integral d E he hen heb a
    (mul_nonneg (inv_nonneg.mpr hα.le) (integral_nonneg hf)) hballs

end HarmonicMeasure.Contact

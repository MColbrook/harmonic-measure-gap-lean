module

public import ParaboloidGlobalDefect
public import LogGradientBoundaryEnergy

@[expose] public section


/-! Uniform weighted supporting-paraboloid area error, with the exact leading
trace term. The global defect mass and every integral are genuinely proved;
the fixed-test constants are chosen before the smoothed function. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_weighted_area_budget (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (hfi : Integrable (hessianTrace v))
    (P : ℝ) (hP : 0≤P) (hbound : ∀ x,v x≤P)
    (hg : Integrable (fun x => ‖gradient v x‖^2))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x)
    (B C : ℝ) (hB0 : 0≤B) (hC0 : 0≤C) (hB : ∀ x,‖gradient ψ x‖≤B)
    (hC : ∀ x y,|ψ y-ψ x-fderiv ℝ ψ x (y-x)|≤C*‖y-x‖^2)
    {α : ℝ} (hα : 0<α) :
    (∫ x,paraboloidDefect d v α x*ψ x)≤α⁻¹*(∫ x,ψ x*hessianTrace v x)+
      B/(2*α*Real.sqrt α)*((∫ x,hessianTrace v x)+(∫ x,‖gradient v x‖^2))+
      C/α^2*(∫ x,‖gradient v x‖^2) := by
  let E := paraboloidDefect d v α
  let k := Real.sqrt α
  have hk : 0<k := Real.sqrt_pos.mpr hα
  have hk2 : k^2=α := Real.sq_sqrt hα.le
  obtain ⟨hEi,hEmass⟩ := paraboloid_defect_integrable_and_mass_bound d hd v hv hpos hf hfi P hP hbound hg hα
  have hEb (x) : 0≤E x ∧ E x≤1 := paraboloidDefect_bounds d hd v hv hf hα x
  have hIi := integrable_compact_gradient_pairing d v ψ hv hψ hcψ
  have hEI : Integrable (fun x => E x*inner ℝ (gradient ψ x) (gradient v x)) := hIi.bdd_mul
    (paraboloidDefect_measurable d v hv hpos α).aestronglyMeasurable
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hEb x).1];exact (hEb x).2))
  have hPoint (x : Ambient d) : E x*inner ℝ (gradient ψ x) (gradient v x)≤
      (B/2)*(k*E x+k⁻¹*‖gradient v x‖^2) := by
    have hi := mul_le_mul_of_nonneg_left ((real_inner_le_norm (gradient ψ x) (gradient v x)).trans
      (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg (gradient v x)))) (hEb x).1
    have hw := weighted_young (a := (1 : ℝ)) (b := ‖gradient v x‖) (hEb x).1 (hEb x).2 hk
    simp only [one_pow,mul_one] at hw
    have hwb := mul_le_mul_of_nonneg_left hw (div_nonneg hB0 (by norm_num : (0 : ℝ)≤2))
    nlinarith only [hi,hwb]
  have hmajor : Integrable (fun x => (B/2)*(k*E x+k⁻¹*‖gradient v x‖^2)) :=
    ((hEi.const_mul k).add (hg.const_mul k⁻¹)).const_mul (B/2)
  have hMid : (∫ x,E x*inner ℝ (gradient ψ x) (gradient v x))≤
      (B/2)*(k*(∫ x,E x)+k⁻¹*(∫ x,‖gradient v x‖^2)) := by
    calc
      _≤∫ x,(B/2)*(k*E x+k⁻¹*‖gradient v x‖^2) := integral_mono hEI hmajor hPoint
      _=(B/2)*((∫ x,k*E x)+(∫ x,k⁻¹*‖gradient v x‖^2)) := by
        rw [integral_const_mul]
        congr 1
        exact integral_add (hEi.const_mul k) (hg.const_mul k⁻¹)
      _=_ := by rw [integral_const_mul,integral_const_mul]
  have hpre := mul_le_mul_of_nonneg_left hMid (inv_nonneg.mpr hα.le)
  have hMass := mul_le_mul_of_nonneg_left hEmass
    (show 0≤α⁻¹*(B/2)*k from mul_nonneg (mul_nonneg (inv_nonneg.mpr hα.le)
      (div_nonneg hB0 (by norm_num))) hk.le)
  have hScaled : α⁻¹*(∫ x,E x*inner ℝ (gradient ψ x) (gradient v x))≤
      α⁻¹*(B/2)*(k*(α⁻¹*(∫ x,hessianTrace v x))+k⁻¹*(∫ x,‖gradient v x‖^2)) := by
    nlinarith only [hpre,hMass]
  have heq : α⁻¹*(B/2)*(k*(α⁻¹*(∫ x,hessianTrace v x))+k⁻¹*(∫ x,‖gradient v x‖^2))=
      B/(2*α*k)*((∫ x,hessianTrace v x)+(∫ x,‖gradient v x‖^2)) := by
    rw [←hk2]
    field_simp
    <;> ring
  rw [heq] at hScaled
  have hMain := paraboloid_integrated_taylor d hd v hv hpos hf P hP hbound ψ hψ hcψ hψn hg C hC0 hC hα
  rw [compact_gradient_pairing_trace d v ψ hv hψ hcψ] at hMain
  simp only [mul_neg,neg_mul,neg_neg] at hMain
  change (∫ x,E x*ψ x)≤α⁻¹*(∫ x,ψ x*hessianTrace v x)+
    B/(2*α*k)*((∫ x,hessianTrace v x)+(∫ x,‖gradient v x‖^2))+C/α^2*(∫ x,‖gradient v x‖^2)
  nlinarith only [hMain,hScaled]

theorem exists_test_paraboloid_area_constants (d : ℕ) (hd : 0<d)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    ∃ B C : ℝ,0≤B ∧ 0≤C ∧ ∀ (v : Ambient d → ℝ),ContDiff ℝ ∞ v → (∀ x,0<v x) →
      (∀ x,0≤hessianTrace v x) → Integrable (hessianTrace v) →
      ∀ P : ℝ,0≤P → (∀ x,v x≤P) → Integrable (fun x => ‖gradient v x‖^2) →
      ∀ α : ℝ,0<α →
      (∫ x,paraboloidDefect d v α x*ψ x)≤α⁻¹*(∫ x,ψ x*hessianTrace v x)+
        B/(2*α*Real.sqrt α)*((∫ x,hessianTrace v x)+(∫ x,‖gradient v x‖^2))+
        C/α^2*(∫ x,‖gradient v x‖^2) := by
  obtain ⟨B,hB0,hB⟩ := exists_cutoff_gradient_bound d ψ hψ hcψ
  obtain ⟨C,hC0,hC⟩ := exists_compact_test_taylor_bound d ψ hψ hcψ
  refine ⟨B,C,hB0,hC0,?_⟩
  intro v hv hpos hf hfi P hP hbound hg α hα
  exact paraboloid_weighted_area_budget d hd v hv hpos hf hfi P hP hbound hg ψ hψ hcψ hψn B C hB0 hC0 hB hC hα

end HarmonicMeasure.Contact

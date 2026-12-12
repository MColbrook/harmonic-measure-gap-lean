module

public import ParaboloidRealArea
public import CompactLaplacianTest

@[expose] public section


/-! Integrated Taylor estimate for the actual contact map, followed by the
proved compact-test integration by parts. The error uses only the actual
global Dirichlet integral; no contact-area budget is a hypothesis. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ENNReal ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_integrated_taylor (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (P : ℝ) (hP : 0≤P) (hbound : ∀ x,v x≤P)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hg : Integrable (fun x => ‖gradient v x‖^2))
    (B : ℝ) (hB0 : 0≤B)
    (hB : ∀ x y,|ψ y-ψ x-fderiv ℝ ψ x (y-x)|≤B*‖y-x‖^2)
    {α : ℝ} (hα : 0<α) :
    (∫ x,paraboloidDefect d v α x*ψ x)≤
      -α⁻¹*(∫ x,inner ℝ (gradient ψ x) (gradient v x))+
       α⁻¹*(∫ x,paraboloidDefect d v α x*inner ℝ (gradient ψ x) (gradient v x))+
       (B/α^2)*(∫ x,‖gradient v x‖^2) := by
  let J := paraboloidJacobian d v α
  let E := paraboloidDefect d v α
  let I := fun x => inner ℝ (gradient ψ x) (gradient v x)
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hIi : Integrable I := integrable_compact_gradient_pairing d v ψ hv hψ hcψ
  have hJb (x) : 0≤J x ∧ J x≤1 := paraboloidJacobian_bounds d hd v hv hf hα x
  have hEb (x) : 0≤E x ∧ E x≤1 := paraboloidDefect_bounds d hd v hv hf hα x
  have hJm : AEStronglyMeasurable J := (paraboloidJacobian_measurable d v hv hpos α).aestronglyMeasurable
  have hEm : AEStronglyMeasurable E := (paraboloidDefect_measurable d v hv hpos α).aestronglyMeasurable
  have hJint (a : Ambient d → ℝ) (ha : Integrable a) : Integrable (fun x => J x*a x) :=
    ha.bdd_mul hJm (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hJb x).1];exact (hJb x).2))
  have hEint (a : Ambient d → ℝ) (ha : Integrable a) : Integrable (fun x => E x*a x) :=
    ha.bdd_mul hEm (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hEb x).1];exact (hEb x).2))
  have hJψ := hJint ψ hψi
  have hEψ := hEint ψ hψi
  have hJI := hJint I hIi
  have hEI := hEint I hIi
  have hdis := paraboloid_displaced_test_integrable d v ψ hv hψ hcψ hψn hg B hB hα
  have hJdis := hJint _ hdis
  have harea := paraboloid_real_weighted_area d hd v hv hpos hf P hP hbound hα ψ
    hψ.continuous.measurable hψn hψi hJdis
  have hmaj : Integrable (fun x => J x*ψ x-α⁻¹*(J x*I x)+(B/α^2)*‖gradient v x‖^2) :=
    (hJψ.sub (hJI.const_mul α⁻¹)).add (hg.const_mul (B/α^2))
  have hp (x : Ambient d) : J x*ψ (paraboloidMap d v α x)≤
      J x*ψ x-α⁻¹*(J x*I x)+(B/α^2)*‖gradient v x‖^2 := by
    have hr := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (paraboloid_test_taylor_bound d v ψ B hB hα x)) (hJb x).1
    have hrem : 0≤(B/α^2)*‖gradient v x‖^2 := by positivity
    have hjr := mul_le_mul_of_nonneg_right (hJb x).2 hrem
    change J x*(ψ (paraboloidMap d v α x)-ψ x+α⁻¹*I x)≤
      J x*((B/α^2)*‖gradient v x‖^2) at hr
    nlinarith only [hr,hjr]
  have hineq := harea.trans (integral_mono hJdis hmaj hp)
  have hadd := integral_add (hJψ.sub (hJI.const_mul α⁻¹)) (hg.const_mul (B/α^2))
  have hsub := integral_sub hJψ (hJI.const_mul α⁻¹)
  simp only [Pi.add_apply,Pi.sub_apply] at hadd hsub
  rw [hadd,hsub,integral_const_mul,integral_const_mul] at hineq
  have hsplit (a : Ambient d → ℝ) (ha : Integrable a) :
      (∫ x,J x*a x)=(∫ x,a x)-(∫ x,E x*a x) := by
    rw [← integral_sub ha (hEint a ha)]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    change J x*a x=a x-(1-J x)*a x
    ring
  rw [hsplit ψ hψi,hsplit I hIi] at hineq
  change (∫ x,E x*ψ x)≤-α⁻¹*(∫ x,I x)+α⁻¹*(∫ x,E x*I x)+(B/α^2)*(∫ x,‖gradient v x‖^2)
  linarith

theorem compact_gradient_pairing_trace (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    (∫ x,inner ℝ (gradient ψ x) (gradient v x))= -(∫ x,ψ x*hessianTrace v x) := by
  have hfirst := compact_hessianTrace_self_adjoint d v ψ hv hψ hcψ
  have hsecond := integral_mul_compact_hessianTrace d v ψ hv hψ hcψ
  have he : (∫ x,inner ℝ (gradient ψ x) (gradient v x))=
      ∫ x,inner ℝ (gradient v x) (gradient ψ x) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => real_inner_comm _ _)
  rw [he]
  linarith [hfirst.2.2,hsecond.2.2]

end HarmonicMeasure.Contact

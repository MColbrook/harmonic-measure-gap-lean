module

public import ParaboloidIntegralTaylor
public import ParaboloidCutoffCross

@[expose] public section


/-! The squared-cutoff defect budget derived from genuine weighted area,
Taylor expansion, compact Green integration by parts and weighted Young.
No global defect integral or pointwise gradient asymptotic is an input. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_squared_cutoff_budget (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (hfi : Integrable (hessianTrace v))
    (P : ℝ) (hP : 0≤P) (hbound : ∀ x,v x≤P)
    (hg : Integrable (fun x => ‖gradient v x‖^2))
    {R α ε B C : ℝ} (hR : 0<R) (hα : 0<α) (hε : 0<ε) (hC : 0≤C)
    (hgrad : ∀ x,‖gradient (squaredDirichletCutoff d R) x‖≤(2*B/R)*dirichletCutoff d R x)
    (hTaylor : ∀ x y,|squaredDirichletCutoff d R y-squaredDirichletCutoff d R x-
      fderiv ℝ (squaredDirichletCutoff d R) x (y-x)|≤C/R^2*‖y-x‖^2) :
    (∫ x,paraboloidDefect d v α x*squaredDirichletCutoff d R x)≤
      α⁻¹*(∫ x,hessianTrace v x)+
      ε*(∫ x,paraboloidDefect d v α x*squaredDirichletCutoff d R x)+
      (B^2/(ε*α^2*R^2)+C/(α^2*R^2))*(∫ x,‖gradient v x‖^2) := by
  let ψ := squaredDirichletCutoff d R
  let E := paraboloidDefect d v α
  have hψ := squaredDirichletCutoff_contDiff d R
  have hcψ := squaredDirichletCutoff_hasCompactSupport d hR
  have hψn (x : Ambient d) : 0≤ψ x := (squaredDirichletCutoff_bounds d R x).1
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hEm : AEStronglyMeasurable E := (paraboloidDefect_measurable d v hv hpos α).aestronglyMeasurable
  have hEb (x) : 0≤E x ∧ E x≤1 := paraboloidDefect_bounds d hd v hv hf hα x
  have hEint (a : Ambient d → ℝ) (ha : Integrable a) : Integrable (fun x => E x*a x) :=
    ha.bdd_mul hEm (ae_of_all _ (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hEb x).1];exact (hEb x).2))
  have hEiψ := hEint ψ hψi
  have hIi := integrable_compact_gradient_pairing d v ψ hv hψ hcψ
  have hEI := hEint _ hIi
  have hCross := integral_paraboloid_cutoff_cross_young d hd v hv hf hR hα hε hgrad hEI hEiψ hg
  have hMain := paraboloid_integrated_taylor d hd v hv hpos hf P hP hbound ψ hψ hcψ hψn hg
    (C/R^2) (div_nonneg hC (sq_nonneg _)) hTaylor hα
  have hTrace := compact_gradient_pairing_trace d v ψ hv hψ hcψ
  rw [hTrace] at hMain
  simp only [neg_mul,mul_neg,neg_neg] at hMain
  have hψfi : Integrable (fun x => ψ x*hessianTrace v x) := hfi.bdd_mul
    hψ.continuous.aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hψn x)]
      exact (squaredDirichletCutoff_bounds d R x).2))
  have hMass : (∫ x,ψ x*hessianTrace v x)≤∫ x,hessianTrace v x := by
    apply integral_mono hψfi hfi
    intro x
    exact (mul_le_mul_of_nonneg_right (squaredDirichletCutoff_bounds d R x).2 (hf x)).trans_eq (one_mul _)
  have hMassAlpha := mul_le_mul_of_nonneg_left hMass (inv_nonneg.mpr hα.le)
  have he : (C/R^2)/α^2=C/(α^2*R^2) := by ring
  rw [he] at hMain
  change (∫ x,E x*ψ x)≤α⁻¹*(∫ x,hessianTrace v x)+ε*(∫ x,E x*ψ x)+
    (B^2/(ε*α^2*R^2)+C/(α^2*R^2))*(∫ x,‖gradient v x‖^2)
  nlinarith only [hMain,hCross,hMassAlpha]

end HarmonicMeasure.Contact

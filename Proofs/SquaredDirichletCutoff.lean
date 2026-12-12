module

public import ParaboloidContact
public import CompactTaylor
public import DirichletCutoff

@[expose] public section


/-! Squared genuine expanding cutoffs and their uniform Taylor constants.
The literal dilation and its gradient rule reuse the attributed MIT Akman
CapacityAffineEnergy proof (Murat Akman, bm-compact), at the frozen revision. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

def squaredDirichletCutoff (d : ℕ) (R : ℝ) (x : Ambient d) : ℝ :=
  dirichletCutoff d R x^2

theorem squaredDirichletCutoff_contDiff (d : ℕ) (R : ℝ) :
    ContDiff ℝ ∞ (squaredDirichletCutoff d R) := (dirichletCutoff_contDiff d R).pow 2

theorem squaredDirichletCutoff_hasCompactSupport (d : ℕ) {R : ℝ} (hR : 0<R) :
    HasCompactSupport (squaredDirichletCutoff d R) := by
  have h : HasCompactSupport (fun x => dirichletCutoff d R x*dirichletCutoff d R x) :=
    (dirichletCutoff_hasCompactSupport d hR).mul_right
  change HasCompactSupport (fun x : Ambient d => dirichletCutoff d R x^2)
  simpa only [pow_two] using h

theorem squaredDirichletCutoff_bounds (d : ℕ) (R : ℝ) (x : Ambient d) :
    0≤squaredDirichletCutoff d R x ∧ squaredDirichletCutoff d R x≤1 := by
  have h := dirichletCutoff_bounds d R x
  change 0≤dirichletCutoff d R x^2 ∧ dirichletCutoff d R x^2≤1
  exact ⟨sq_nonneg _,by nlinarith⟩

theorem squaredDirichletCutoff_eq_one (d : ℕ) {R : ℝ} (hR : 0<R)
    {x : Ambient d} (hx : ‖x‖≤R) : squaredDirichletCutoff d R x=1 := by
  rw [squaredDirichletCutoff,dirichletCutoff_eq_one d hR hx,one_pow]

theorem gradient_squaredDirichletCutoff (d : ℕ) (R : ℝ) (x : Ambient d) :
    gradient (squaredDirichletCutoff d R) x=
      (2*dirichletCutoff d R x) • gradient (dirichletCutoff d R) x := by
  have h := ((dirichletCutoff_contDiff d R).differentiable (by simp) x).hasFDerivAt.pow 2
  change gradient (fun y : Ambient d => dirichletCutoff d R y^2) x=
    (2*dirichletCutoff d R x) • gradient (dirichletCutoff d R) x
  simp only [gradient,h.fderiv,Nat.cast_ofNat,Nat.reduceSub,pow_one,nsmul_eq_mul,map_smul]

theorem exists_squaredDirichletCutoff_gradient_bound (d : ℕ) :
    ∃ B : ℝ,0<B ∧ ∀ R : ℝ,0<R → ∀ x : Ambient d,
      ‖gradient (squaredDirichletCutoff d R) x‖≤(2*B/R)*dirichletCutoff d R x := by
  obtain ⟨B,hB,hgrad⟩ := exists_dirichletCutoff_gradient_bound d
  refine ⟨B,hB,?_⟩
  intro R hR x
  rw [gradient_squaredDirichletCutoff,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) (dirichletCutoff_bounds d R x).1)]
  have h := mul_le_mul_of_nonneg_left (hgrad R hR x)
    (mul_nonneg (by norm_num : (0 : ℝ)≤2) (dirichletCutoff_bounds d R x).1)
  convert! h using 1 <;> ring

theorem exists_squaredDirichletCutoff_taylor_bound (d : ℕ) :
    ∃ B : ℝ,0≤B ∧ ∀ R : ℝ,0<R → ∀ x y : Ambient d,
      |squaredDirichletCutoff d R y-squaredDirichletCutoff d R x-
        fderiv ℝ (squaredDirichletCutoff d R) x (y-x)|≤B/R^2*‖y-x‖^2 := by
  let ψ : Ambient d → ℝ := fun x => (unitDirichletBump d : Ambient d → ℝ) x^2
  have hψ : ContDiff ℝ ∞ ψ := (unitDirichletBump d).contDiff.pow 2
  have hcψ : HasCompactSupport ψ := by
    have h : HasCompactSupport (fun x => (unitDirichletBump d : Ambient d → ℝ) x*
        (unitDirichletBump d : Ambient d → ℝ) x) := (unitDirichletBump d).hasCompactSupport.mul_right
    simpa only [ψ,pow_two] using h
  obtain ⟨B,hB,hTaylor⟩ := exists_compact_taylor_bound ψ hψ hcψ
  refine ⟨B,hB,?_⟩
  intro R hR x y
  have hgrad : gradient (squaredDirichletCutoff d R) x=R⁻¹ • gradient ψ (R⁻¹ • x) :=
    BMCompactCapacityV2.gradient_comp_const_smul hψ R⁻¹ x
  have hder : fderiv ℝ (squaredDirichletCutoff d R) x (y-x)=
      fderiv ℝ ψ (R⁻¹ • x) (R⁻¹ • y-R⁻¹ • x) := by
    rw [←inner_gradient_left,←inner_gradient_left,hgrad,←smul_sub,
      real_inner_smul_left,real_inner_smul_right]
  have hnorm : ‖R⁻¹ • y-R⁻¹ • x‖^2=R⁻¹^2*‖y-x‖^2 := by
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),mul_pow]
  have hv (z : Ambient d) : ψ (R⁻¹ • z)=squaredDirichletCutoff d R z := rfl
  have h := hTaylor (R⁻¹ • x) (R⁻¹ • y)
  rw [hv,hv,hnorm,←hder] at h
  convert! h using 1 <;> ring

end HarmonicMeasure.Contact

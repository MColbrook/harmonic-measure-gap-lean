module

public import SquaredDirichletCutoff
public import WeightedYoung
public import ParaboloidDefect

@[expose] public section


/-! Weighted Young absorption for the actual defect and actual squared
expanding cutoff. No integral bound for the defect is assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_cutoff_cross_young (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x)
    {R α ε B : ℝ} (hR : 0<R) (hα : 0<α) (hε : 0<ε)
    (hgrad : ∀ x,‖gradient (squaredDirichletCutoff d R) x‖≤(2*B/R)*dirichletCutoff d R x)
    (x : Ambient d) :
    α⁻¹*paraboloidDefect d v α x*
        inner ℝ (gradient (squaredDirichletCutoff d R) x) (gradient v x)≤
      ε*(paraboloidDefect d v α x*squaredDirichletCutoff d R x)+
      B^2/(ε*α^2*R^2)*‖gradient v x‖^2 := by
  let E := paraboloidDefect d v α x
  let a := dirichletCutoff d R x
  let g := ‖gradient v x‖
  have hE : 0≤E ∧ E≤1 := paraboloidDefect_bounds d hd v hv hf hα x
  have hinner : inner ℝ (gradient (squaredDirichletCutoff d R) x) (gradient v x)≤
      (2*B/R)*a*g := by
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hgrad x) (norm_nonneg _))
  calc
    _≤α⁻¹*E*((2*B/R)*a*g) :=
      mul_le_mul_of_nonneg_left hinner (mul_nonneg (inv_nonneg.mpr hα.le) hE.1)
    _=2*E*a*(B/(α*R)*g) := by field_simp
    _≤ε*E*a^2+ε⁻¹*(B/(α*R)*g)^2 := weighted_young hE.1 hE.2 hε
    _=_ := by
      change ε*E*a^2+ε⁻¹*(B/(α*R)*g)^2=ε*(E*a^2)+B^2/(ε*α^2*R^2)*g^2
      field_simp
      <;> ring

theorem integral_paraboloid_cutoff_cross_young (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x)
    {R α ε B : ℝ} (hR : 0<R) (hα : 0<α) (hε : 0<ε)
    (hgrad : ∀ x,‖gradient (squaredDirichletCutoff d R) x‖≤(2*B/R)*dirichletCutoff d R x)
    (hcross : Integrable (fun x => paraboloidDefect d v α x*
      inner ℝ (gradient (squaredDirichletCutoff d R) x) (gradient v x)))
    (hcutoff : Integrable (fun x => paraboloidDefect d v α x*squaredDirichletCutoff d R x))
    (hg : Integrable (fun x => ‖gradient v x‖^2)) :
    α⁻¹*(∫ x,paraboloidDefect d v α x*
        inner ℝ (gradient (squaredDirichletCutoff d R) x) (gradient v x))≤
      ε*(∫ x,paraboloidDefect d v α x*squaredDirichletCutoff d R x)+
      B^2/(ε*α^2*R^2)*(∫ x,‖gradient v x‖^2) := by
  have h := integral_mono (hcross.const_mul α⁻¹)
    ((hcutoff.const_mul ε).add (hg.const_mul (B^2/(ε*α^2*R^2))))
    (fun x => by simpa only [Pi.add_apply,mul_assoc] using
      paraboloid_cutoff_cross_young d hd v hv hf hR hα hε hgrad x)
  simp only [Pi.add_apply,Pi.mul_apply] at h
  have he := integral_add (hcutoff.const_mul ε) (hg.const_mul (B^2/(ε*α^2*R^2)))
  rw [he,integral_const_mul,integral_const_mul,integral_const_mul] at h
  exact h

end HarmonicMeasure.Contact

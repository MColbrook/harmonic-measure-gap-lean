module

public import CompactTaylor
public import ParaboloidContact
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section


/-! A genuine uniform Taylor remainder for the fixed compact smooth test.
Reuses Mathlib's convex mean-value theorem; no remainder estimate is assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Metric
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem exists_compact_test_taylor_bound (d : ℕ) (ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    ∃ B : ℝ,0≤B ∧ ∀ x y,|ψ y-ψ x-fderiv ℝ ψ x (y-x)|≤B*‖y-x‖^2 :=
  HarmonicMeasure.Analytic.exists_compact_taylor_bound ψ hψ hcψ

theorem paraboloid_test_taylor_bound (d : ℕ) (v ψ : Ambient d → ℝ)
    (B : ℝ) (hB : ∀ x y,|ψ y-ψ x-fderiv ℝ ψ x (y-x)|≤B*‖y-x‖^2)
    {α : ℝ} (hα : 0<α) (x : Ambient d) :
    |ψ (paraboloidMap d v α x)-ψ x+α⁻¹*inner ℝ (gradient ψ x) (gradient v x)|≤
      B/α^2*‖gradient v x‖^2 := by
  have h := hB x (paraboloidMap d v α x)
  have hs : paraboloidMap d v α x-x=-(α⁻¹ • gradient v x) := by rw [paraboloidMap];abel
  rw [hs,map_neg,map_smul] at h
  rw [← inner_gradient_left] at h
  simp only [smul_eq_mul,sub_neg_eq_add,norm_neg,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hα),mul_pow] at h
  convert! h using 1 <;> ring

end HarmonicMeasure.Contact

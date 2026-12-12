module

public import DeterminantMean
public import HessianMaximum
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section


/-! Determinant bounds for the actual supporting-paraboloid derivative. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Matrix
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

theorem paraboloid_derivative_isPositive (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) {α : ℝ} (hα : 0<α) (x : Ambient d)
    (hx : x∈paraboloidAdmissible d v α) :
    (1-α⁻¹ • rawHessian v x).toLinearMap.IsPositive := by
  refine ⟨LinearMap.IsSymmetric.one.sub ((rawHessian_isSymmetric d v hv x).smul (by simp)),?_⟩
  intro a
  change 0 ≤ inner ℝ (a-α⁻¹ • rawHessian v x a) a
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hb := mul_le_mul_of_nonneg_left (hx.1 a) (inv_nonneg.mpr hα.le)
  rw [real_inner_comm] at hb
  have he : α⁻¹*(α*‖a‖^2)=‖a‖^2 := by field_simp
  rw [he] at hb
  linarith

theorem paraboloid_derivative_trace (d : ℕ) (v : Ambient d → ℝ) (α : ℝ) (x : Ambient d) :
    LinearMap.trace ℝ (Ambient d) (1-α⁻¹ • rawHessian v x).toLinearMap=
      (d : ℝ)-α⁻¹*hessianTrace v x := by
  change LinearMap.trace ℝ (Ambient d) (1-α⁻¹ • (rawHessian v x).toLinearMap)=_
  rw [map_sub,map_smul,LinearMap.trace_one,finrank_euclideanSpace_fin]
  rfl

theorem paraboloid_derivative_det_mean (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) {α : ℝ} (hα : 0<α)
    (x : Ambient d) (hx : x∈paraboloidAdmissible d v α) :
    0≤(1-α⁻¹ • rawHessian v x).det ∧
      (1-α⁻¹ • rawHessian v x).det≤(1-hessianTrace v x/((d : ℝ)*α))^d ∧
      0≤1-hessianTrace v x/((d : ℝ)*α) := by
  let A := (1-α⁻¹ • rawHessian v x)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let M := LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap
  have hM : M.PosSemidef := LinearMap.posSemidef_toMatrix_iff b |>.mpr
    (paraboloid_derivative_isPositive d v hv hα x hx)
  have htr : M.trace=(d : ℝ)-α⁻¹*hessianTrace v x := by
    rw [← LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    exact paraboloid_derivative_trace d v α x
  have he : M.trace/(d : ℝ)=1-hessianTrace v x/((d : ℝ)*α) := by
    rw [htr]
    field_simp
    <;> ring
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hdet : M.det=A.det := LinearMap.det_toMatrix b.toBasis A.toLinearMap
  refine ⟨?_,?_,?_⟩
  · rw [← hdet]
    exact hM.det_nonneg
  · rw [← hdet,← he]
    exact posSemidef_det_le_trace_mean hd M hM
  · rw [← he]
    exact div_nonneg hM.trace_nonneg hdR.le

theorem paraboloid_derivative_det_bounds (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x)
    {α : ℝ} (hα : 0<α) (x : Ambient d) (hx : x∈paraboloidAdmissible d v α) :
    0≤(1-α⁻¹ • rawHessian v x).det ∧ (1-α⁻¹ • rawHessian v x).det≤1 := by
  obtain ⟨hn,hb,hm⟩ := paraboloid_derivative_det_mean d hd v hv hα x hx
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  refine ⟨hn,hb.trans ?_⟩
  exact pow_le_one₀ hm (by have := div_nonneg (hf x) (mul_pos hdR hα).le;linarith)

theorem paraboloid_derivative_det_quadratic (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hf : ∀ x,0≤hessianTrace v x)
    {α : ℝ} (hα : 0<α) (x : Ambient d) (hx : x∈paraboloidAdmissible d v α) :
    (1-α⁻¹ • rawHessian v x).det≤1-hessianTrace v x/α+(hessianTrace v x/α)^2/2 := by
  obtain ⟨_,hb,hm⟩ := paraboloid_derivative_det_mean d hd v hv hα x hx
  have hdR : (0 : ℝ)<d := by exact_mod_cast hd
  have hfd : hessianTrace v x/α≤d := by
    have hb' : hessianTrace v x≤(d : ℝ)*α := (div_le_one (mul_pos hdR hα)).mp (by linarith)
    exact (div_le_iff₀ hα).mpr hb'
  have he : 1-hessianTrace v x/((d : ℝ)*α)=1-(hessianTrace v x/α)/(d : ℝ) := by ring
  rw [he] at hb
  exact hb.trans (mean_power_le_trace_quadratic hd (div_nonneg (hf x) hα.le) hfd)

end HarmonicMeasure.Contact

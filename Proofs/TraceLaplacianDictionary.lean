module

public import JetHessianBridge
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section


/-! The actual Frechet/Riesz Hessian trace equals Mathlib's literal Laplacian
under genuine pointwise C2 data. Reuses Mathlib's orthonormal trace formula. -/
noncomputable section
open InnerProductSpace
open HarmonicMeasure.Reduction
open scoped ContDiff Laplacian InnerProductSpace
namespace HarmonicMeasure.Contact

theorem hessianTrace_eq_mathlib_laplacian (d : ℕ) (f : Ambient d → ℝ) (x : Ambient d)
    (hf : ContDiffAt ℝ 2 f x) : hessianTrace f x=Δ f x := by
  rw [hessianTrace,LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ),
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [rawHessian_eq_riesz_comp d f x hf]
  simp only [ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe]
  rw [real_inner_comm]
  change inner ℝ ((toDual ℝ (Ambient d)).symm
    ((fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.basisFun (Fin d) ℝ i)))
      (EuclideanSpace.basisFun (Fin d) ℝ i)=_
  rw [toDual_symm_apply,iteratedFDeriv_two_apply]
  simp

end HarmonicMeasure.Contact

module

public import KelvinDivergence
public import EuclideanDivergence
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section


/-! The exact scalar Laplacian/gradient-divergence dictionary on the native
Euclidean space. Reuse: Akman's MIT EuclideanDivergence coordinate trace and
Mathlib's actual Riesz duality and second-derivative Laplacian formulas. -/
noncomputable section
set_option autoImplicit false
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace Laplacian
namespace HarmonicMeasure.Potential

theorem hasFDerivAt_gradient_contDiffAt_two (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (gradient u)
      ((toDual ℝ (Euclidean d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by norm_num)
  exact (toDual ℝ (Euclidean d)).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hd.hasFDerivAt

theorem inner_fderiv_gradient_contDiffAt_two (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hu : ContDiffAt ℝ 2 u x) (v w : Euclidean d) :
    inner ℝ (fderiv ℝ (gradient u) x v) w=fderiv ℝ (fderiv ℝ u) x v w := by
  rw [(hasFDerivAt_gradient_contDiffAt_two d hu).fderiv,ContinuousLinearMap.comp_apply]
  have he := congrArg (fun l : Euclidean d→L[ℝ] ℝ=>l w)
    ((toDual ℝ (Euclidean d)).apply_symm_apply (fderiv ℝ (fderiv ℝ u) x v))
  simpa only [ContinuousLinearEquiv.coe_coe,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    InnerProductSpace.toDual_apply_apply] using he

theorem classicalDivergence_gradient_eq_laplacian (d : ℕ) {u : Euclidean d→ℝ}
    {x : Euclidean d} (hu : ContDiffAt ℝ 2 u x) :
    BMCompactPDE.classicalDivergence (gradient u) x=Δ u x := by
  rw [BMCompactPDE.classicalDivergence_eq_sum_fderiv_coordinates]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin d) ℝ)) x]
  apply Finset.sum_congr rfl
  intro i _
  rw [←EuclideanSpace.inner_basisFun_real,inner_fderiv_gradient_contDiffAt_two d hu]
  rw [←bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  rfl

end HarmonicMeasure.Potential

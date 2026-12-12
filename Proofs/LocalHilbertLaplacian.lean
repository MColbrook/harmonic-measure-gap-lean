module

public import PDEFoundation.Analysis.HilbertDictionary

@[expose] public section


/-! Pointwise C2 version of the exact native/Hilbert dictionary. This adapts the
accepted Apache-2 Elliptic HilbertDictionary and HilbertLaplacian proofs; it
replaces their unnecessary global smoothness premise by the local premise
actually used in the derivative calculation. -/

set_option autoImplicit false
namespace HarmonicMeasure.Potential
open PDE PDE.Internal InnerProductSpace
open scoped Laplacian

/-- The diagonal second derivative identity needs only C2 at the point. -/
theorem iteratedFDeriv_two_dirDeriv2_at (d : ℕ) {f : HilbertVec d → ℝ}
    {x : HilbertVec d} (hf : ContDiffAt ℝ 2 f x) (v : HilbertVec d) :
    iteratedFDeriv ℝ 2 f x ![v, v] = dirDeriv2 v f x := by
  have hfdC : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x := hfdC.differentiableAt (by norm_num)
  have hcalc : fderiv ℝ (fun y => fderiv ℝ f y v) x =
      (fderiv ℝ (fderiv ℝ f) x).flip v := by
    have h := fderiv_clm_apply (𝕜 := ℝ) (c := fun y => fderiv ℝ f y)
      (u := fun _ : HilbertVec d => v) hfd (differentiableAt_const v)
    simpa using h
  rw [iteratedFDeriv_two_apply, dirDeriv2, hcalc]
  simp [ContinuousLinearMap.flip_apply]

/-- Exact pointwise dictionary; no global C2 hypothesis. -/
theorem laplacian_comp_native_toHilbert_symm_at (d : ℕ)
    (f : Vec d → ℝ) (x : Vec d) (hf : ContDiffAt ℝ 2 f x) :
    Δ (f ∘ toHilbert.symm) (toHilbert x) = euclideanCoordLaplacian f x := by
  have hcd : ContDiffAt ℝ 2 (f ∘ toHilbert.symm) (toHilbert x) := by
    exact hf.comp _ (toHilbert.symm : HilbertVec d ≃L[ℝ] Vec d).contDiff.contDiffAt
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f ∘ toHilbert.symm) (hilbertBasis d)) (toHilbert x)]
  simp only [euclideanCoordLaplacian]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_dirDeriv2_at d hcd, dirDeriv2_single_comp_toHilbert_symm]

/-- Exact converse dictionary for a function given on the genuine Hilbert
Euclidean space. -/
theorem native_laplacian_comp_toHilbert_at (d : ℕ)
    (f : HilbertVec d → ℝ) (x : Vec d) (hf : ContDiffAt ℝ 2 f (toHilbert x)) :
    euclideanCoordLaplacian (f ∘ toHilbert) x = Δ f (toHilbert x) := by
  have hg : ContDiffAt ℝ 2 (f ∘ toHilbert) x :=
    hf.comp x (toHilbert : Vec d ≃L[ℝ] HilbertVec d).contDiff.contDiffAt
  have h := laplacian_comp_native_toHilbert_symm_at d (f ∘ toHilbert) x hg
  have heq : (f ∘ toHilbert) ∘ toHilbert.symm = f := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [heq] at h
  exact h.symm

end HarmonicMeasure.Potential

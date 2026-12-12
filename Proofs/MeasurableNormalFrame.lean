module

public import ActualSpatialEnvelopeBudget
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section


/-! A literal measurable normal-adapted frame from a Householder reflection.
Reuses Mathlib's orthogonal reflection and reflection_sub proof. The explicit
rational projection formula proves measurability, including its zero-vector
case, without postulating a measurable selector. -/
noncomputable section
open Set Filter MeasureTheory Submodule
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def reflectionNormalFrame (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) :
    OrthonormalBasis (Fin (m+1)) ℝ (Ambient (m+1)) :=
  (EuclideanSpace.basisFun (Fin (m+1)) ℝ).map
    (reflection (ℝ ∙ ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x))ᗮ)

theorem reflectionNormalFrame_zero (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1))
    (hg : gradient v x≠0) : reflectionNormalFrame m v x 0=normalMap (m+1) v x := by
  have hn : ‖normalMap (m+1) v x‖=1 := unitGradient_norm_eq_one (m+1) _ hg
  have hb : ‖(EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0‖=1 := by simp
  simp only [reflectionNormalFrame,OrthonormalBasis.map_apply]
  exact reflection_sub (hb.trans hn.symm)

theorem reflectionNormalFrame_apply (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) (i : Fin (m+1)) :
    reflectionNormalFrame m v x i=(EuclideanSpace.basisFun (Fin (m+1)) ℝ) i-
      (2 : ℝ) • ((inner ℝ ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x)
        ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) i)/
          ‖(EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x‖^2) •
            ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x)) := by
  simp [reflectionNormalFrame,OrthonormalBasis.map_apply,reflection_orthogonal_apply,reflection_singleton_apply]
  <;>module

theorem reflectionNormalFrame_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (i : Fin (m+1)) :
    Measurable (fun x => reflectionNormalFrame m v x i) := by
  have hn := normalMap_measurable (m+1) v hv
  have hEq : (fun x => reflectionNormalFrame m v x i)=
      (fun x => (EuclideanSpace.basisFun (Fin (m+1)) ℝ) i-
        (2 : ℝ) • ((inner ℝ ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x)
          ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) i)/
            ‖(EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x‖^2) •
              ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) 0-normalMap (m+1) v x))) :=
    funext (fun x => reflectionNormalFrame_apply m v x i)
  rw [hEq]
  fun_prop

end HarmonicMeasure.Contact

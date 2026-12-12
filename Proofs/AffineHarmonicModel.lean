module

public import HarmonicMeasure.ContactGeometry.ContactNormal
public import Mathlib.Tactic

@[expose] public section


/-!
The positive affine local model of Section 6. Its Hessian vanishes, so all tangential eigenvalues and the normal Hessian ratio are zero.
-/
noncomputable section
open Filter Set Metric InnerProductSpace
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.LocalModels
variable (d : ℕ) [NeZero d]

def affineModel (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  c+inner ℝ a x

theorem affineModel_contDiff (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    ContDiff ℝ ∞ (affineModel d a c) :=
  contDiff_const.add (innerSL ℝ a).contDiff

theorem affineModel_gradient (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    gradient (affineModel d a c)=fun _ => a := by
  funext x
  have h : HasFDerivAt (affineModel d a c) (innerSL ℝ a) x :=
    (innerSL ℝ a).hasFDerivAt.const_add c
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  rw [toDual_gradient,h.fderiv]
  rfl

theorem affineModel_hessian (a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : rawHessian (affineModel d a c) x=0 := by
  unfold rawHessian
  rw [affineModel_gradient]
  simp

theorem affineModel_trace (a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : hessianTrace (affineModel d a c) x=0 := by
  simp [hessianTrace,affineModel_hessian]

theorem affineModel_normal_ratio (a : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    normalSecond (rawHessian (affineModel d a c) x) (gradient (affineModel d a c) x)/
      energyWeight (affineModel d a c) x=0 := by
  simp [affineModel_hessian,normalSecond]

theorem affine_positive_harmonic_model (a : EuclideanSpace ℝ (Fin d)) (ha : a≠0)
    (c : ℝ) (hc : 0 < c) :
    ContDiff ℝ ∞ (affineModel d a c) ∧
      ∃ r : ℝ,0 < r ∧ ∀ x∈ball (0 : EuclideanSpace ℝ (Fin d)) r,
        0 < affineModel d a c x ∧ gradient (affineModel d a c) x≠0 ∧
        0 < energyWeight (affineModel d a c) x ∧
        hessianTrace (affineModel d a c) x=0 ∧
        normalSecond (rawHessian (affineModel d a c) x) (gradient (affineModel d a c) x)/
          energyWeight (affineModel d a c) x=0 ∧
        rawHessian (affineModel d a c) x=0 := by
  have haNorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  refine ⟨affineModel_contDiff d a c,c/(2*‖a‖),div_pos hc (by positivity),?_⟩
  intro x hx
  have hxNorm : ‖x‖<c/(2*‖a‖) := by simpa only [mem_ball,dist_zero_right] using hx
  have hProd : ‖x‖*(2*‖a‖)<c := (lt_div_iff₀ (by positivity)).mp hxNorm
  have hLower : -(‖a‖*‖x‖) ≤ inner ℝ a x := neg_le_of_abs_le (abs_real_inner_le_norm a x)
  have hPos : 0 < affineModel d a c x := by unfold affineModel; nlinarith
  have hGrad : gradient (affineModel d a c) x=a := congrFun (affineModel_gradient d a c) x
  refine ⟨hPos,by rwa [hGrad],?_,affineModel_trace d a c x,
    affineModel_normal_ratio d a c x,affineModel_hessian d a c x⟩
  exact pointWeight_pos _ _ hPos (by rw [hGrad];exact haNorm)

end HarmonicMeasure.LocalModels

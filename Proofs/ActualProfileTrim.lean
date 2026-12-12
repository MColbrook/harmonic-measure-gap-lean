module

public import ActualSpatialMinorantBudget

@[expose] public section


/-! The source Hessian/energy bad-region control bounds the actual weighted
first-moment profile. All actual signed integrability is established before
integrating the pointwise Hessian estimate. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem actual_profile_le_hessianControl (d : ℕ) (v ψ : Ambient d → ℝ)
    (hpos : ∀ x,0<v x) (hψ0 : ∀ x,0≤ψ x) (x : Ambient d) :
    (ψ x*energyWeight v x)*(1+|curvature v x|)≤
      ((d : ℝ)+1)*(ψ x*(energyWeight v x+‖rawHessian v x‖)) := by
  have h := weightedCurvature_abs_le d (EuclideanSpace.basisFun (Fin d) ℝ)
    (v x) (gradient v x) (rawHessian v x) (hpos x)
  have hW : 0≤energyWeight v x := pointWeight_nonnegative _ _ (hpos x)
  change energyWeight v x*|curvature v x|≤((d : ℝ)+1)*‖rawHessian v x‖ at h
  have hp := mul_le_mul_of_nonneg_left h (hψ0 x)
  have hExtra : 0≤(d : ℝ)*(ψ x*energyWeight v x) :=
    mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (hψ0 x) hW)
  nlinarith

theorem actual_bad_profile_integral_le_hessianControl (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) (hψ : Continuous ψ)
    (hψCompact : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x) (A : Set (Ambient d)) :
    (∫ x in Aᶜ,(ψ x*energyWeight v x)*(1+|curvature v x|))≤
      ((d : ℝ)+1)*(∫ x in Aᶜ,ψ x*(energyWeight v x+‖rawHessian v x‖)) := by
  have hP := (actual_weighted_firstMomentProfile_integrable d v ψ hv hpos hψ hψCompact hψ0).integrableOn (s := Aᶜ)
  have hC : Integrable (fun x => ψ x*(energyWeight v x+‖rawHessian v x‖)) :=
    ((cutoff_weight_integrable d v ψ hv hpos hψ hψCompact).add
      (cutoff_hessianControl_integrable d v ψ hv hψ hψCompact)).congr (ae_of_all _ fun x => by change ψ x*energyWeight v x+ψ x*‖rawHessian v x‖=_;ring)
  have h := integral_mono hP ((hC.const_mul ((d : ℝ)+1)).integrableOn)
    (actual_profile_le_hessianControl d v ψ hpos hψ0)
  simpa only [integral_const_mul] using h

end HarmonicMeasure.Contact

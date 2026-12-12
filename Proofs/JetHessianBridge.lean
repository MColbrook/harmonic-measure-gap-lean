module

public import LocalHessianCritical
public import FullJetCluster

@[expose] public section


/-! Literal Riesz gradient/Hessian transport of actual full derivative jets.
All identities follow by differentiating the continuous linear Riesz map. -/
noncomputable section
open Filter Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem rawHessian_eq_riesz_comp (d : ℕ) (f : Ambient d → ℝ) (x : Ambient d)
    (hf : ContDiffAt ℝ 2 f x) :
    rawHessian f x=(InnerProductSpace.toDual ℝ (Ambient d)).symm.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ f) x) := by
  have hDf : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h := (InnerProductSpace.toDual ℝ (Ambient d)).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hDf.differentiableAt (by norm_num)).hasFDerivAt
  exact h.fderiv

theorem rawHessian_norm_eq_nested (d : ℕ) (f : Ambient d → ℝ) (x : Ambient d)
    (hf : ContDiffAt ℝ 2 f x) : ‖rawHessian f x‖=‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [rawHessian_eq_riesz_comp d f x hf]
  exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.toLinearIsometry.norm_toContinuousLinearMap_comp

theorem gradient_tendsto_of_fderiv (d : ℕ) (f : ℕ → Ambient d → ℝ)
    (g : Ambient d → ℝ) (x : Ambient d)
    (h : Tendsto (fun n => fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ g x))) :
    Tendsto (fun n => gradient (f n) x) atTop (𝓝 (gradient g x)) := by
  exact ((InnerProductSpace.toDual ℝ (Ambient d)).symm.continuous.tendsto _).comp h

theorem rawHessian_tendsto_of_nested (d : ℕ) (f : ℕ → Ambient d → ℝ)
    (g : Ambient d → ℝ) (x : Ambient d)
    (hf : ∀ n,ContDiffAt ℝ 2 (f n) x) (hg : ContDiffAt ℝ 2 g x)
    (h : Tendsto (fun n => fderiv ℝ (fderiv ℝ (f n)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ g) x))) :
    Tendsto (fun n => rawHessian (f n) x) atTop (𝓝 (rawHessian g x)) := by
  have hc : Continuous (fun L : Ambient d →L[ℝ] Ambient d →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ (Ambient d)).symm.toContinuousLinearMap.comp L) := by fun_prop
  convert (hc.tendsto _).comp h using 1
  · funext n
    exact rawHessian_eq_riesz_comp d (f n) x (hf n)
  · exact congrArg (fun y => 𝓝 y) (rawHessian_eq_riesz_comp d g x hg)

end HarmonicMeasure.Contact

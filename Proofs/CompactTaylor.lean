module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section


/-! Uniform Taylor bounds from actual compact second derivatives.
Mathlib's compact range and convex mean-value proofs are reused. -/
noncomputable section
open Filter Set Metric
open scoped Topology ContDiff
namespace HarmonicMeasure.Analytic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_nonneg_compact_upper (a : E → ℝ) (ha : Continuous a)
    (hc : HasCompactSupport a) : ∃ B : ℝ,0≤B ∧ ∀ x,a x≤B := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous ha
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x
  exact ((le_abs_self (a x)).trans (hC x)).trans (le_max_left _ _)

theorem taylor_remainder_of_second_derivative_bound (f : E → ℝ)
    (hf : Differentiable ℝ f) (hD : Differentiable ℝ (fderiv ℝ f))
    (B : ℝ) (hB : 0≤B) (hb : ∀ z,‖fderiv ℝ (fderiv ℝ f) z‖≤B)
    (x y : E) : |f y-f x-fderiv ℝ f x (y-x)|≤B*‖y-x‖^2 := by
  have hLip (z : E) : ‖fderiv ℝ f z-fderiv ℝ f x‖≤B*‖z-x‖ :=
    (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := fderiv ℝ f) (fun z _ => hD z) (fun z _ => hb z) (mem_univ x) (mem_univ z)
  have hball (z : E) (hz : z∈closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z-fderiv ℝ f x‖≤B*‖y-x‖ :=
    (hLip z).trans (mul_le_mul_of_nonneg_left (by simpa only [mem_closedBall,dist_eq_norm] using hz) hB)
  have hx : x∈closedBall x ‖y-x‖ := mem_closedBall_self (norm_nonneg _)
  have hy : y∈closedBall x ‖y-x‖ := by simp only [mem_closedBall,dist_eq_norm,le_refl]
  have hm := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f x) (fun z _ => hf z) hball hx hy
  simpa only [Real.norm_eq_abs,pow_two,mul_assoc] using hm

theorem exists_compact_taylor_bound (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ B : ℝ,0≤B ∧ ∀ x y,|f y-f x-fderiv ℝ f x (y-x)|≤B*‖y-x‖^2 := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hDD : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := hD.fderiv_right (by simp)
  have hcD : HasCompactSupport (fderiv ℝ f) := hc.fderiv (𝕜 := ℝ)
  have hcDD : HasCompactSupport (fderiv ℝ (fderiv ℝ f)) := hcD.fderiv (𝕜 := ℝ)
  let D := fderiv ℝ (fderiv ℝ f)
  have hcD' : IsCompact (tsupport D) := hcDD
  have hDCont : Continuous D := hDD.continuous
  have hN : Continuous (fun z : E => ‖D z‖) := by
    simpa only [Function.comp_def] using
      (@continuous_norm (E →L[ℝ] (E →L[ℝ] ℝ)) inferInstance).comp hDCont
  have hbound : ∃ B : ℝ,0≤B ∧ ∀ z,‖D z‖≤B := by
    by_cases hne : (tsupport D).Nonempty
    · obtain ⟨z,hz,hmax⟩ := hcD'.exists_isMaxOn hne hN.continuousOn
      refine ⟨‖D z‖,(D z).opNorm_nonneg,?_⟩
      intro w
      by_cases hw : w∈tsupport D
      · exact hmax hw
      · rw [image_eq_zero_of_notMem_tsupport hw]
        simpa only [ContinuousLinearMap.opNorm_zero] using ((D z).opNorm_nonneg)
    · refine ⟨0,le_refl _,?_⟩
      intro w
      have hw : w∉tsupport D := fun h => hne ⟨w,h⟩
      rw [image_eq_zero_of_notMem_tsupport hw]
      exact (ContinuousLinearMap.opNorm_zero : ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖=0).le
  obtain ⟨B,hB,hb⟩ := hbound
  refine ⟨B,hB,?_⟩
  exact taylor_remainder_of_second_derivative_bound f (hf.differentiable (by simp))
    (hD.differentiable (by simp)) B hB hb

end HarmonicMeasure.Analytic

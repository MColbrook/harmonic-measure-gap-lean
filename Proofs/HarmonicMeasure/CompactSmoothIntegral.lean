module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


/-! Smooth integration against a genuine finite compactly carried measure.
Derivative bounds are obtained from actual compactness. The differentiation
step reuses Patrick Massot's Mathlib ParametricIntegral proof. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff
namespace HarmonicMeasure

universe u v
variable {X Z : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]

theorem integrable_continuous_of_compact_carried (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) {f : Y → Z} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  apply (integrable_const B).mono' hf.aestronglyMeasurable
  filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
  exact hB y hy

theorem continuous_integral_of_compact_carried (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) {F : X × Y → Z} (hF : Continuous F) :
    Continuous (fun x => ∫ y,F (x,y) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x₀
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn hF.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Filter.Eventually.of_forall fun x =>
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
    exact hB (x,y) ⟨Metric.ball_subset_closedBall hx,hy⟩
  · exact integrable_const B
  · exact ae_of_all _ fun y => (hF.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto

def firstPartial (F : X × Y → Z) (p : X × Y) : X →L[ℝ] Z :=
  fderiv ℝ F p ∘L ContinuousLinearMap.inl ℝ X Y

theorem hasFDerivAt_integral_of_compact_carried (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) {F : X × Y → Z}
    (hF : ContDiff ℝ 1 F) (x₀ : X) :
    HasFDerivAt (fun x => ∫ y,F (x,y) ∂μ) (∫ y,firstPartial F (x₀,y) ∂μ) x₀ := by
  have hG : Continuous (firstPartial F) :=
    (hF.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x₀ 1).prod hK).exists_bound_of_continuousOn hG.continuousOn
  have hdiff (x : X) (y : Y) : HasFDerivAt (fun z => F (z,y)) (firstPartial F (x,y)) x := by
    have hin : HasFDerivAt (fun z : X => (z,y)) (ContinuousLinearMap.inl ℝ X Y) x := by
      convert (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x) using 1 <;> ext z <;> rfl
    exact (hF.differentiable_one (x,y)).hasFDerivAt.comp x hin
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ zero_lt_one)
  · exact Filter.Eventually.of_forall fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact integrable_continuous_of_compact_carried μ K hK hμ
      (hF.continuous.comp (continuous_const.prodMk continuous_id))
  · exact (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy x hx
    exact hB (x,y) ⟨Metric.ball_subset_closedBall hx,hy⟩
  · exact integrable_const B
  · exact ae_of_all _ fun y x _ => hdiff x y

/-- Every finite order of joint smoothness is preserved. No derivative
integrability or uniform-bound hypothesis is inserted: compactness proves it. -/
theorem contDiff_integral_of_compact_carried (n : ℕ) (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) {F : X × Y → Z}
    (hF : ContDiff ℝ n F) : ContDiff ℝ n (fun x => ∫ y,F (x,y) ∂μ) := by
  induction n generalizing Z with
  | zero =>
    exact contDiff_zero.mpr (continuous_integral_of_compact_carried μ K hK hμ hF.continuous)
  | succ n ih =>
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_cast;omega)
    have hG : ContDiff ℝ n (firstPartial F) :=
      (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have hder (x : X) := hasFDerivAt_integral_of_compact_carried μ K hK hμ hF1 x
    have hGint := ih hG
    change ContDiff ℝ ((n : WithTop ℕ∞)+1) (fun x => ∫ y,F (x,y) ∂μ)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt,by simp,?_⟩
    simpa only [(funext (fun x => (hder x).fderiv))] using hGint

theorem contDiff_infty_integral_of_compact_carried (μ : Measure Y) [IsFiniteMeasure μ]
    (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) {F : X × Y → Z}
    (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun x => ∫ y,F (x,y) ∂μ) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_integral_of_compact_carried n μ K hK hμ (hF.of_le (by simp))

end HarmonicMeasure

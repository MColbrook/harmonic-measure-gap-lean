module

public import HarmonicMeasure.RegularizedLogBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section


/-! Dominated removal of regularization in the actual compact-cutoff
log-gradient boundary term, including all critical points. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem gradient_hasCompactSupport (d : ℕ) (ψ : Ambient d → ℝ)
    (hcψ : HasCompactSupport ψ) : HasCompactSupport (gradient ψ) := by
  exact (hcψ.fderiv (𝕜 := ℝ)).comp_left (map_zero (toDual ℝ (Ambient d)).symm)

theorem log_inner_global_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) :
    |Real.log ‖a‖*inner ℝ a b| ≤ (1+‖a‖^2)*‖b‖ := by
  calc
    _ = |Real.log ‖a‖| * |inner ℝ a b| := abs_mul _ _
    _ ≤ |Real.log ‖a‖| * (‖a‖*‖b‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a b) (abs_nonneg _)
    _ = |‖a‖*Real.log ‖a‖| * ‖b‖ := by rw [abs_mul,abs_of_nonneg (norm_nonneg a)]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_mul_log_le_sq_add_one (norm_nonneg a)) (norm_nonneg b)

/-- The actual cutoff term has an integrable polynomial majorant independent
of ε∈(0,1]. Consequently the regularized boundary integral converges to the
literal log|grad v| expression, with its zero-critical convention. -/
theorem integral_regularized_log_boundary_tendsto (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)) ∧
      Tendsto (fun ε : ℝ => ∫ x,regularizedLogNorm ε (gradient v x)*inner ℝ (gradient v x) (gradient ψ x))
        (𝓝[>] 0) (𝓝 (∫ x,Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x))) := by
  have hg : Continuous (gradient v) := (smooth_gradient d v hv).continuous
  have hψg : Continuous (gradient ψ) := (smooth_gradient d ψ hψ).continuous
  have hcψg : HasCompactSupport (gradient ψ) := gradient_hasCompactSupport d ψ hcψ
  let D : Ambient d → ℝ := fun x => 3*(1+‖gradient v x‖^2)*‖gradient ψ x‖
  have hD : Integrable D :=
    ((continuous_const.mul (continuous_const.add (hg.norm.pow 2))).mul hψg.norm).integrable_of_hasCompactSupport hcψg.norm.mul_left
  have ht : Integrable (fun x => Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)) := by
    apply hD.mono' ((Real.measurable_log.comp hg.norm.measurable).mul
      (hg.inner (𝕜 := ℝ) hψg).measurable).aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact (log_inner_global_bound (gradient v x) (gradient ψ x)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖gradient v x‖]) (norm_nonneg _))
  have hevent : ∀ᶠ ε : ℝ in 𝓝[>] 0,0<ε ∧ ε≤1 := by
    filter_upwards [self_mem_nhdsWithin,
      (show ∀ᶠ ε : ℝ in 𝓝 0,ε<1 from gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
    exact ⟨hε,hε1.le⟩
  refine ⟨ht,tendsto_integral_filter_of_dominated_convergence D ?_ ?_ hD ?_⟩
  · filter_upwards [hevent] with ε hε
    have hlog : Continuous (fun x => regularizedLogNorm ε (gradient v x)) := by
      unfold regularizedLogNorm
      exact continuous_const.mul (((hg.norm.pow 2).add continuous_const).log
        (fun x => (regularized_denominator_pos hε.1 _).ne'))
    exact (hlog.mul (hg.inner (𝕜 := ℝ) hψg)).aestronglyMeasurable
  · filter_upwards [hevent] with ε hε
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact regularized_log_inner_global_bound (gradient v x) (gradient ψ x) hε.1 hε.2
  · exact ae_of_all _ fun x =>
      (regularized_log_inner_tendsto (gradient v x) (gradient ψ x)).mono_left nhdsWithin_le_nhds

end HarmonicMeasure.Contact

module

public import HarmonicMeasure.Reduction.WeakTailLimit
public import HarmonicMeasure.Reduction.LinearGrowthClip

@[expose] public section


/-!
One narrowly convergent, first-moment uniformly integrable sequence transports
every continuous function of at most linear growth.  The subsequence and limit
are fixed before the test function is quantified.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

namespace HarmonicMeasure.Reduction

theorem tendsto_integral_linearGrowth (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hweak : Tendsto νs atTop (𝓝 ν))
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs)
    (B : ℝ → ℝ) (hB : Continuous B) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x, |B x| ≤ C * (1 + |x|)) :
    Tendsto (fun n => ∫ x, B x ∂(νs n : Measure ℝ)) atTop
      (𝓝 (∫ x, B x ∂(ν : Measure ℝ))) := by
  have hi := hUI.integrable_limit νs ν hweak his
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (100 * (C + 1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδeq : 100 * (C + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 12 * C * δ < ε / 2 := by
    nlinarith [mul_nonneg hC hδ.le]
  obtain ⟨R, hR, htail, htails⟩ := hUI.common_tail_radius νs ν hweak his δ hδ
  let F : ℝ →ᵇ ℝ := clippedTest B hB C R hC (by linarith) hbound
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak F
  have hnear := (Metric.tendsto_nhds.mp hF) (ε / 2) (by linarith)
  filter_upwards [htails, hnear] with n hn hnear_n
  change |(∫ x, B x ∂(νs n : Measure ℝ)) - ∫ x, B x ∂(ν : Measure ℝ)| < ε
  change |(∫ x, B (clip R x) ∂(νs n : Measure ℝ)) -
    ∫ x, B (clip R x) ∂(ν : Measure ℝ)| < ε / 2 at hnear_n
  have hEn := (integral_clip_error_le (νs n) (his n) B hB C R hC hR hbound).trans
    (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4 * C))
  have hE := (integral_clip_error_le ν hi B hB C R hC hR hbound).trans
    (mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ 4 * C))
  have htri := abs_sub_le
    (∫ x, B x ∂(νs n : Measure ℝ))
    (∫ x, B (clip R x) ∂(νs n : Measure ℝ))
    (∫ x, B x ∂(ν : Measure ℝ))
  have htri' := abs_sub_le
    (∫ x, B (clip R x) ∂(νs n : Measure ℝ))
    (∫ x, B (clip R x) ∂(ν : Measure ℝ))
    (∫ x, B x ∂(ν : Measure ℝ))
  rw [abs_sub_comm (∫ x, B (clip R x) ∂(ν : Measure ℝ))
    (∫ x, B x ∂(ν : Measure ℝ))] at htri'
  nlinarith

theorem weak_UI_transports_all_linearGrowth (νs : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ) (hweak : Tendsto νs atTop (𝓝 ν))
    (his : ∀ n, Integrable (fun x : ℝ => x) (νs n : Measure ℝ))
    (hUI : FirstMomentTailUI νs) :
    Integrable (fun x : ℝ => x) (ν : Measure ℝ) ∧
    ∀ B : ℝ → ℝ, Continuous B →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |B x| ≤ C * (1 + |x|)) →
      Integrable B (ν : Measure ℝ) ∧
      Tendsto (fun n => ∫ x, B x ∂(νs n : Measure ℝ)) atTop
        (𝓝 (∫ x, B x ∂(ν : Measure ℝ))) := by
  have hi := hUI.integrable_limit νs ν hweak his
  refine ⟨hi, ?_⟩
  intro B hB hbound
  obtain ⟨C, hC, hdom⟩ := hbound
  exact ⟨integrable_of_linearGrowth ν hi B hB C hdom,
    tendsto_integral_linearGrowth νs ν hweak his hUI B hB C hC hdom⟩

end HarmonicMeasure.Reduction


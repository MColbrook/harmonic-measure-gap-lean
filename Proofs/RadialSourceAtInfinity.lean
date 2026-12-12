module

public import RadialVectorAtInfinity
public import UniformCarrierIntegralLimit

@[expose] public section


/-! Far-field norm expansion for the integral of a radial vector field against
an actual finite compactly carried source. Uniform bounded-shift control is
integrated; no desired source asymptotic is supplied. -/
noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction

theorem radial_source_norm_at_infinity (d : ℕ) (hd : 1≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (c : ℝ → ℝ) (hcont : Continuous c) (k : ℝ)
    (hc : Tendsto (fun r : ℝ => r^d*c r) atTop (𝓝 k)) :
    Tendsto (fun x : Ambient d => ‖x‖^(d-1)*
      ‖∫ y,c ‖x-y‖ • (x-y) ∂μ‖) (cocompact (Ambient d)) (𝓝 (|k| *μ.real univ)) := by
  obtain ⟨B,hBound⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : Ambient d → Ambient d) K)
  let C := max B 1
  have hC : 0≤C := (zero_le_one : (0 : ℝ)≤1).trans (le_max_right B 1)
  have hKsub : K⊆closedBall (0 : Ambient d) C := by
    intro y hy
    apply mem_closedBall_zero_iff.mpr
    exact (hBound y hy).trans (le_max_left B 1)
  have hμC : μ (closedBall (0 : Ambient d) C)ᶜ=0 := by
    apply le_antisymm _ bot_le
    exact (measure_mono (compl_subset_compl.mpr hKsub)).trans_eq hμ
  let G (x : Ambient d) := ∫ y,c ‖x-y‖ • (x-y) ∂μ
  let F (x y : Ambient d) :=
    ‖x‖^(d-1) • (c ‖x-y‖ • (x-y))-k • (‖x‖⁻¹ • x)
  have hzero := norm_integral_tendsto_zero_of_uniform_carrier μ
    (closedBall (0 : Ambient d) C) hμC (cocompact (Ambient d)) F
    (radial_vector_bounded_shift_limit d hd hC c k hc)
  have hi (x : Ambient d) : Integrable (fun y => c ‖x-y‖ • (x-y)) μ :=
    HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
      ((hcont.comp (continuous_const.sub continuous_id).norm).smul
        (continuous_const.sub continuous_id))
  have he (x : Ambient d) : (∫ y,F x y ∂μ)=
      ‖x‖^(d-1) • G x-(μ.real univ*k) • (‖x‖⁻¹ • x) := by
    dsimp only [F,G]
    have hscaled : Integrable
        (fun y => ‖x‖^(d-1) • (c ‖x-y‖ • (x-y))) μ := by
      exact HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
        (by fun_prop)
    have hconstant : Integrable (fun _y : Ambient d => k • (‖x‖⁻¹ • x)) μ :=
      integrable_const _
    rw [integral_sub hscaled hconstant,integral_smul,integral_const]
    simp only [Measure.real_def,smul_smul,mul_assoc]
  have hr : Tendsto (fun x : Ambient d => ‖x‖) (cocompact (Ambient d)) atTop :=
    tendsto_norm_cocompact_atTop
  have hM : 0≤μ.real univ := ENNReal.toReal_nonneg
  have hdist : ∀ᶠ x : Ambient d in cocompact (Ambient d),
      dist (‖x‖^(d-1)*‖G x‖) (|k| *μ.real univ)≤‖∫ y,F x y ∂μ‖ := by
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with x hx
    have hu : ‖‖x‖⁻¹ • x‖=1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
    have href : ‖(μ.real univ*k) • (‖x‖⁻¹ • x)‖=|k| *μ.real univ := by
      rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_mul,abs_of_nonneg hM,mul_comm]
    have h := abs_norm_sub_norm_le (‖x‖^(d-1) • G x)
      ((μ.real univ*k) • (‖x‖⁻¹ • x))
    rw [href,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg x) (d-1)),←he x] at h
    simpa only [Real.dist_eq] using h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hdist,Metric.tendsto_nhds.mp hzero ε hε] with x hx hsmall
  have hz : ‖∫ y,F x y ∂μ‖<ε := by
    simpa only [Real.dist_eq,sub_zero,abs_norm] using hsmall
  exact hx.trans_lt hz

end HarmonicMeasure.Heat

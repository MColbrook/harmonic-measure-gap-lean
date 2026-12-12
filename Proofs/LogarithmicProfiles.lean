module

public import LogarithmicRates

@[expose] public section


/-! Uniform logarithmic upper bounds and extended critical-point lower
profiles. Eventual inequalities express the intended limsup/liminf directly,
without real-valued liminf defaults for potentially unbounded sequences. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem log_div_logScale_upper {ρ A M p : ℝ}
    (hρ : 0<ρ) (hρ1 : ρ<1) (hA : 0<A) (hM : 0<M) (hbound : A≤M*ρ^p) :
    Real.log A/logScale ρ≤ -p+Real.log M/logScale ρ := by
  have h := negativeLog_div_logScale_lower hρ hρ1 hA hM hbound
  rw [neg_div] at h
  linarith

theorem eventually_uniform_log_upper_of_power_bound {X : Type*} (F : ℝ → X → ℝ)
    {M p : ℝ} (hM : 0<M) (hF : ∀ ρ : ℝ,0<ρ → ∀ x,0<F ρ x ∧ F ρ x≤M*ρ^p) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x,Real.log (F ρ x)/logScale ρ≤ -p+ε := by
  intro ε hε
  have herr : Tendsto (fun ρ : ℝ => Real.log M/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    logScale_tendsto.const_div_atTop (Real.log M)
  have he := herr.eventually (gt_mem_nhds hε)
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ρ<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall,he] with ρ hρ hρ1 herrρ
  intro x
  have h := log_div_logScale_upper hρ hρ1 (hF ρ hρ x).1 hM (hF ρ hρ x).2
  linarith

theorem log_div_scale_tendsto_one {C : ℝ} (hC : 0<C) :
    Tendsto (fun ρ : ℝ => Real.log (C/ρ)/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have herr : Tendsto (fun ρ : ℝ => Real.log C/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    logScale_tendsto.const_div_atTop (Real.log C)
  have hh : Tendsto (fun ρ : ℝ => 1+Real.log C/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add herr
  apply hh.congr'
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ρ<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall] with ρ hρ hρ1
  rw [Real.log_div hC.ne' hρ.ne',logScale_eq_neg_log]
  have hlog : Real.log ρ≠0 := (Real.log_neg hρ hρ1).ne
  field_simp
  <;>ring

theorem eventually_shiftedLogProfile_lower_of_power_bound (F B : ℝ → ℝ) {M p b : ℝ}
    (hM : 0<M) (hF : ∀ ρ : ℝ,0<ρ → 0≤F ρ ∧ F ρ≤M*ρ^p)
    (hB : Tendsto (fun ρ => B ρ/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 b)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (p+b-ε)≤shiftedLogProfile (logScale ρ) (B ρ) (F ρ) := by
  intro ε hε
  have herr : Tendsto (fun ρ : ℝ => Real.log M/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    logScale_tendsto.const_div_atTop (Real.log M)
  have htarget : Tendsto (fun ρ => p-Real.log M/logScale ρ+B ρ/logScale ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (p+b)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := p)).sub herr).add hB
  have he := htarget.eventually (lt_mem_nhds (show p+b-ε<p+b by linarith))
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ρ<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall,he] with ρ hρ hρ1 hval
  exact (ENNReal.ofReal_le_ofReal hval.le).trans
    (shiftedLogProfile_lower_of_power_bound hρ hρ1 (hF ρ hρ).1 hM (hF ρ hρ).2)

end HarmonicMeasure.Heat

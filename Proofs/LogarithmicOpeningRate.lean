module

public import LogarithmicSelfBound
public import LogarithmicRates

@[expose] public section


/-! Absorption and negligible logarithmic correction on the actual heat
logarithmic scale. This scalar step is separate from the canonical heat
application which proves every entropy and opening premise. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Analytic

theorem log_max_div_logScale_tendsto (Y : ℝ → ℝ) {A B : ℝ}
    (hA : 0≤A) (hB : 0≤B)
    (hY : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Y ρ≤A+B*logScale ρ) :
    Tendsto (fun ρ => Real.log (max 1 (Y ρ))/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let K := 1+A+B
  have hK : 0<K := by dsimp [K];linarith
  have hL : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),1≤logScale ρ :=
    logScale_tendsto.eventually (eventually_ge_atTop 1)
  have hUpper : Tendsto (fun ρ => (Real.log K+Real.log (logScale ρ))/logScale ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hl := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp logScale_tendsto
    have hc := logScale_tendsto.const_div_atTop (Real.log K)
    simpa only [pow_one,one_mul,add_zero,add_div,zero_add,Function.comp_def] using hc.add hl
  apply squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [hL] with ρ hρ
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) (by linarith)
  · filter_upwards [hL,hY] with ρ hρ hYρ
    have hLp : 0<logScale ρ := by linarith
    have hBmul := mul_le_mul_of_nonneg_left hρ hA
    have hBound : max 1 (Y ρ)≤K*logScale ρ := by
      apply max_le
      · have hk1 : 1≤K := by dsimp [K];linarith
        nlinarith only [hk1,hρ]
      · dsimp [K]
        nlinarith only [hYρ,hBmul,hρ]
    have hp : 0<max 1 (Y ρ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hl := Real.log_le_log hp hBound
    rw [Real.log_mul hK.ne' hLp.ne'] at hl
    exact div_le_div_of_nonneg_right hl hLp.le

theorem entropy_gap_eventually_of_opening (Y H Z : ℝ → ℝ) {D c B : ℝ}
    (hD : 0≤D) (hc : 0≤c) (hB : 0≤B)
    (hdata : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      H ρ≤B*logScale ρ ∧
      Y ρ≤H ρ+D+c*Real.log (max 1 (Y ρ)) ∧
      Z ρ≤H ρ+D+c*Real.log (max 1 (Y ρ))) :
    ∀ η : ℝ,0<η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),(Z ρ-H ρ)/logScale ρ≤η := by
  let c1 := 1+c
  have hc1 : 0<c1 := by dsimp [c1];linarith
  let A := 2*D+2*c1*max (Real.log (2*c1)-1) 0+1
  have hA : 0≤A := by dsimp [A];positivity
  have hL : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0≤logScale ρ :=
    logScale_tendsto.eventually (eventually_ge_atTop 0)
  have hGrowth : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Y ρ≤A+(2*B)*logScale ρ := by
    filter_upwards [hdata,hL] with ρ hρ hLρ
    have hl : 0≤Real.log (max 1 (Y ρ)) := Real.log_nonneg (le_max_left _ _)
    have hself : Y ρ≤(D+B*logScale ρ)+c1*Real.log (max 1 (Y ρ)) := by
      dsimp [c1]
      linarith [hρ.1,hρ.2.1]
    have hb := logarithmic_self_bound (add_nonneg hD (mul_nonneg hB hLρ)) hc1 hself
    dsimp only [A]
    nlinarith only [hb]
  have hlog := log_max_div_logScale_tendsto Y hA (by positivity : 0≤2*B) hGrowth
  have hCorr : Tendsto (fun ρ => (D+c*Real.log (max 1 (Y ρ)))/logScale ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hd := logScale_tendsto.const_div_atTop D
    simpa only [add_div,mul_div_assoc,zero_add,mul_zero] using hd.add (hlog.const_mul c)
  intro η hη
  have hSmall := hCorr.eventually (gt_mem_nhds hη)
  have hLp : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<logScale ρ :=
    logScale_tendsto.eventually (eventually_gt_atTop 0)
  filter_upwards [hdata,hSmall,hLp] with ρ hρ hSmallρ hLpρ
  have hGap : Z ρ-H ρ≤D+c*Real.log (max 1 (Y ρ)) := by linarith [hρ.2.2]
  exact (div_le_div_of_nonneg_right hGap hLpρ.le).trans hSmallρ.le

end HarmonicMeasure.Heat

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section


/-! Logarithmic consequences of actual positive power bounds. The gradient
profile deliberately takes value infinity at zero; replacing log(0) by its
real default would invalidate the moving-point Fatou argument. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

def logScale (ρ : ℝ) : ℝ := Real.log (1/ρ)

theorem logScale_eq_neg_log (ρ : ℝ) : logScale ρ= -Real.log ρ := by
  simp only [logScale,one_div,Real.log_inv]

theorem logScale_pos {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) : 0<logScale ρ := by
  rw [logScale_eq_neg_log]
  exact neg_pos.mpr (Real.log_neg hρ hρ1)

theorem logScale_tendsto : Tendsto logScale (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro M
  have he : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Real.log ρ≤ -M :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-M))
  filter_upwards [he] with ρ hρ
  rw [logScale_eq_neg_log]
  linarith

theorem negativeLog_div_logScale_lower {ρ A M p : ℝ}
    (hρ : 0<ρ) (hρ1 : ρ<1) (hA : 0<A) (hM : 0<M) (hbound : A≤M*ρ^p) :
    p-Real.log M/logScale ρ≤(-Real.log A)/logScale ρ := by
  have hL := logScale_pos hρ hρ1
  have hlog := Real.log_le_log hA hbound
  rw [Real.log_mul hM.ne' (Real.rpow_pos_of_pos hρ p).ne',Real.log_rpow hρ] at hlog
  have hh : p*logScale ρ-Real.log M≤ -Real.log A := by rw [logScale_eq_neg_log];linarith
  have heq : p-Real.log M/logScale ρ=(p*logScale ρ-Real.log M)/logScale ρ := by
    field_simp [hL.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right hh hL.le

theorem eventually_negativeLog_lower_of_power_bound (F : ℝ → ℝ) {M p : ℝ}
    (hM : 0<M) (hF : ∀ ρ : ℝ,0<ρ → 0<F ρ ∧ F ρ≤M*ρ^p) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      p-ε≤(-Real.log (F ρ))/logScale ρ := by
  intro ε hε
  have herr : Tendsto (fun ρ : ℝ => Real.log M/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    logScale_tendsto.const_div_atTop (Real.log M)
  have he : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Real.log M/logScale ρ<ε := herr.eventually (gt_mem_nhds hε)
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ρ<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hsmall,he] with ρ hρ hρ1 herrρ
  have h := negativeLog_div_logScale_lower hρ hρ1 (hF ρ hρ).1 hM (hF ρ hρ).2
  linarith

def shiftedLogProfile (L B A : ℝ) : ℝ≥0∞ :=
  if A=0 then ∞ else ENNReal.ofReal ((B-Real.log A)/L)

theorem shiftedLogProfile_measurable (L B : ℝ) : Measurable (shiftedLogProfile L B) := by
  unfold shiftedLogProfile
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.sub Real.measurable_log).div_const L).ennreal_ofReal

theorem shiftedLogProfile_lower_of_power_bound {ρ A M p B : ℝ}
    (hρ : 0<ρ) (hρ1 : ρ<1) (hA : 0≤A) (hM : 0<M) (hbound : A≤M*ρ^p) :
    ENNReal.ofReal (p-Real.log M/logScale ρ+B/logScale ρ)≤
      shiftedLogProfile (logScale ρ) B A := by
  by_cases hz : A=0
  · simp only [shiftedLogProfile,hz,ite_true,le_top]
  · rw [shiftedLogProfile,if_neg hz]
    apply ENNReal.ofReal_le_ofReal
    have hh := negativeLog_div_logScale_lower hρ hρ1 (lt_of_le_of_ne hA (Ne.symm hz)) hM hbound
    have heq : (B-Real.log A)/logScale ρ=B/logScale ρ+(-Real.log A)/logScale ρ := by ring
    rw [heq]
    linarith

end HarmonicMeasure.Heat

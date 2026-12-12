module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section


/-! Removal of a genuinely derived expanding-cutoff error, retaining its
exact leading constant. No unbounded real liminf default is used. -/
open Filter
open scoped Topology
namespace HarmonicMeasure.Analytic

theorem absorbed_cutoff_budget_limit {Y : ℝ → ℝ} {a b c A R0 : ℝ}
    (hbudget : ∀ R : ℝ,1<R → Y R≤a+R⁻¹*Y R+b*R⁻¹+c*(R⁻¹)^2)
    (hlocal : ∀ R : ℝ,max 1 R0<R → A≤Y R) : A≤a := by
  let Q : ℝ → ℝ := fun r => (a+b*r+c*r^2)/(1-r)
  have hQ : ContinuousAt Q 0 := by
    apply ContinuousAt.div
    · fun_prop
    · fun_prop
    · norm_num
  have hInv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 (0 : ℝ)) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun R : ℝ => Q R⁻¹) atTop (𝓝 a) := by
    simpa only [Q,Function.comp_def,mul_zero,zero_pow (by decide : (2 : ℕ)≠0),add_zero,sub_zero,div_one] using hQ.tendsto.comp hInv
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop (max 1 R0)] with R hR
  have hR1 : 1<R := (le_max_left _ _).trans_lt hR
  have hRp : 0<R := lt_trans zero_lt_one hR1
  have hInv1 : R⁻¹<1 := by
    rw [inv_eq_one_div]
    exact (div_lt_one hRp).mpr hR1
  have hden : 0<1-R⁻¹ := sub_pos.mpr hInv1
  have hY : Y R≤Q R⁻¹ := by
    change Y R≤(a+b*R⁻¹+c*(R⁻¹)^2)/(1-R⁻¹)
    apply (le_div_iff₀ hden).mpr
    have hb := hbudget R hR1
    nlinarith only [hb]
  exact (hlocal R hR).trans hY

end HarmonicMeasure.Analytic

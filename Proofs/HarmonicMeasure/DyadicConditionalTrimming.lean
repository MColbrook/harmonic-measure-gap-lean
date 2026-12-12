module

public import HarmonicMeasure.DyadicConditionalCounts
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Actual Markov trimming of regular levels with conditional regular mass
below (log_2 n)^-2. The exceptional probability is bounded by the explicit
constant 6*C0*mu(univ)/log_2 n and tends to zero. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem measure_large_smallConditionalCount_block_le (d C0 n : ℕ)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ] (t : ℝ) (hn : 2≤n) :
    μ {x | (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))<
      (dyadicSmallConditionalCount d μ t n (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)}≤
      ENNReal.ofReal (6*(C0 : ℝ)*(μ univ).toReal/(Real.log (n : ℝ)/Real.log 2)) := by
  let L : ℝ := Real.log (n : ℝ)/Real.log 2
  let T : ℝ := (n : ℝ)/(6*L)
  let β : ℝ≥0∞ := ENNReal.ofReal ((L^2)⁻¹)
  have hnr : (1 : ℝ)<n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) hn)
  have hL : 0<L := div_pos (Real.log_pos hnr) (Real.log_pos (by norm_num))
  have hT : 0<T := div_pos (zero_lt_one.trans hnr) (mul_pos (by norm_num) hL)
  have hsub : {x | T<(dyadicSmallConditionalCount d μ t n (C0*n) β x : ℝ)}⊆
      {x | ENNReal.ofReal T≤(dyadicSmallConditionalCount d μ t n (C0*n) β x : ℝ≥0∞)} := by
    intro x hx
    change ENNReal.ofReal T≤(dyadicSmallConditionalCount d μ t n (C0*n) β x : ℝ≥0∞)
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hx.le
  have hb := measure_large_dyadicSmallConditionalCount_le d μ t n (C0*n) β
    (ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top
  have hcard : ((Finset.Ico n (C0*n)).card : ℝ≥0∞)≤((C0*n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show (Finset.Ico n (C0*n)).card≤C0*n by simp)
  calc
    _ ≤ μ {x | ENNReal.ofReal T≤(dyadicSmallConditionalCount d μ t n (C0*n) β x : ℝ≥0∞)} :=
      measure_mono hsub
    _ ≤ (((Finset.Ico n (C0*n)).card : ℝ≥0∞)*β*μ univ)/ENNReal.ofReal T := hb
    _ ≤ (((C0*n : ℕ) : ℝ≥0∞)*β*μ univ)/ENNReal.ofReal T := by gcongr
    _ = _ := by
      dsimp only [β]
      rw [←ENNReal.ofReal_natCast (C0*n),←ENNReal.ofReal_toReal (measure_ne_top μ univ),
        ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_div_of_pos hT]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      dsimp only [T,L]
      push_cast
      field_simp [(zero_lt_one.trans hnr).ne',(Real.log_pos hnr).ne',
        (Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']
      <;>ring

 theorem measure_large_smallConditionalCount_tendsto_zero (d C0 : ℕ)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun n : ℕ => μ {x | (n : ℝ)/(6*(Real.log (n : ℝ)/Real.log 2))<
      (dyadicSmallConditionalCount d μ t n (C0*n)
        (ENNReal.ofReal (((Real.log (n : ℝ)/Real.log 2)^2)⁻¹)) x : ℝ)}) atTop (𝓝 0) := by
  let C : ℝ := 6*(C0 : ℝ)*(μ univ).toReal
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)/Real.log 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).atTop_div_const (Real.log_pos (by norm_num))
  have hreal : Tendsto (fun n : ℕ => C/(Real.log (n : ℝ)/Real.log 2)) atTop (𝓝 0) := by
    simpa only [mul_zero,div_eq_mul_inv,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hlog).const_mul C
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C/(Real.log (n : ℝ)/Real.log 2)))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.tendsto 0 |>.comp hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact measure_large_smallConditionalCount_block_le d C0 n μ t hn

end HarmonicMeasure.Approximation

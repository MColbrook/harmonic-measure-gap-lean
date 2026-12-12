module

public import HarmonicMeasure.ApproximationParameters

@[expose] public section


/-! Actual asymptotic parameter conclusions for the capacity buffer construction.
The manuscript's floor(n^(1/10)) and c*n/(10*J*N*log_2(n)^3) are retained. -/
noncomputable section
open Filter Set Function
open scoped Topology ENNReal
namespace HarmonicMeasure.Approximation

 theorem bufferDenominator_eventually_pos :
    ∀ᶠ n in atTop,0<bufferDenominator n := by
  filter_upwards [bufferCount_eventually_pos,eventually_ge_atTop 2] with n hN hn
  have hNreal : (0 : ℝ)<bufferCount n := by exact_mod_cast hN
  have hnreal : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0<Real.log (n : ℝ)/Real.log 2 := div_pos
    (Real.log_pos (by exact_mod_cast (show 1<n by omega))) (Real.log_pos (by norm_num))
  dsimp only [bufferDenominator]
  positivity

 theorem bufferWeight_tendsto_atTop (c : ℝ) (hc : 0<c) (J : ℕ) (hJ : 0<J) :
    Tendsto (bufferWeight c J) atTop atTop := by
  have hJreal : (0 : ℝ)<J := by exact_mod_cast hJ
  have hright : Tendsto bufferDenominator atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨bufferDenominator_tendsto_zero,bufferDenominator_eventually_pos⟩
  have hi := hright.inv_tendsto_nhdsGT_zero
  have hk : 0<c/(10*(J : ℝ)) := div_pos hc (by positivity)
  have hh : Tendsto (fun n => c/(10*(J : ℝ))*(bufferDenominator n)⁻¹) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hk hi
  apply hh.congr'
  filter_upwards [bufferCount_eventually_pos,eventually_ge_atTop 2] with n hN hn
  have hNreal : (0 : ℝ)<bufferCount n := by exact_mod_cast hN
  have hnreal : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hlog : 0<Real.log (n : ℝ)/Real.log 2 := div_pos
    (Real.log_pos (by exact_mod_cast (show 1<n by omega))) (Real.log_pos (by norm_num))
  dsimp only [bufferWeight,bufferDenominator]
  field_simp

 theorem bufferLoss_tendsto_zero (J : ℕ) :
    Tendsto (fun n => 2*(J : ℝ)/(bufferCount n : ℝ)) atTop (𝓝 0) := by
  have hNreal : Tendsto (fun n => (bufferCount n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp bufferCount_tendsto_atTop
  exact tendsto_const_nhds.div_atTop hNreal

 theorem bufferLoss_ennreal_tendsto_zero (J : ℕ) :
    Tendsto (fun n => ENNReal.ofReal (2*(J : ℝ)/(bufferCount n : ℝ))) atTop (𝓝 0) := by
  simpa only [Function.comp_def,ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (bufferLoss_tendsto_zero J)

 theorem bufferRatio_tendsto_atTop (c : ℝ) (hc : 0<c) (J : ℕ) (hJ : 0<J)
    (D : ℝ) (hD : 0<D) :
    Tendsto (fun n => (2 : ℝ)^(bufferWeight c J n/D)) atTop atTop :=
  (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
    (Filter.Tendsto.atTop_div_const hD (bufferWeight_tendsto_atTop c hc J hJ))

 theorem bufferParameters_eventually_admissible (c : ℝ) (hc : 0<c)
    (J : ℕ) (hJ : 0<J) (D : ℝ) (hD : 0<D) :
    ∀ᶠ n in atTop,0<bufferCount n ∧ D≤bufferWeight c J n ∧
      5≤(2 : ℝ)^(bufferWeight c J n/D) := by
  filter_upwards [bufferCount_eventually_pos,
    (bufferWeight_tendsto_atTop c hc J hJ).eventually_ge_atTop D,
    (bufferRatio_tendsto_atTop c hc J hJ D hD).eventually_ge_atTop 5] with n hN hw hA
  exact ⟨hN,hw,hA⟩

end HarmonicMeasure.Approximation

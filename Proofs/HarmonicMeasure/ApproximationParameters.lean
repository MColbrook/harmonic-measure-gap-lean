module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! The approximation uses the manuscript's actual count floor(n^(1/10)).
The normalizing denominator tends to zero; its reciprocal gives the
capacity crossing weight that tends to infinity. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

def bufferCount (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/10 : ℝ)⌋₊
def bufferDenominator (n : ℕ) : ℝ :=
  (bufferCount n : ℝ)*(Real.log (n : ℝ)/Real.log 2)^3/(n : ℝ)
def bufferWeight (c : ℝ) (J n : ℕ) : ℝ :=
  c*(n : ℝ)/(10*(J : ℝ)*(bufferCount n : ℝ)*(Real.log (n : ℝ)/Real.log 2)^3)

 theorem bufferCount_tendsto_atTop : Tendsto bufferCount atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ)<1/10)).comp tendsto_natCast_atTop_atTop)

 theorem bufferCount_eventually_pos : ∀ᶠ n in atTop,0<bufferCount n :=
  bufferCount_tendsto_atTop.eventually (eventually_gt_atTop 0)

 theorem bufferDenominator_tendsto_zero :
    Tendsto bufferDenominator atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => (Real.log x)^3/x^(9/10 : ℝ)) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop (3 : ℝ)
      (by norm_num : (0 : ℝ)<9/10)).tendsto_div_nhds_zero
    convert hh using 1
    ext x
    congr 1
    exact (Real.rpow_natCast (Real.log x) 3).symm
  have hmajor : Tendsto (fun n : ℕ =>
      (Real.log (n : ℝ)/Real.log 2)^3/(n : ℝ)^(9/10 : ℝ)) atTop (𝓝 0) := by
    have hl := (hlog.div_const ((Real.log 2)^3)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    convert hl using 1
    · ext n
      dsimp only [Function.comp_apply]
      rw [div_pow]
      ring
    · simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hlogpos : 0<Real.log (n : ℝ)/Real.log 2 := div_pos
      (Real.log_pos (by exact_mod_cast (show 1<n by omega))) (Real.log_pos (by norm_num))
    dsimp only [bufferDenominator]
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hlogpos : 0<Real.log (n : ℝ)/Real.log 2 := div_pos
      (Real.log_pos (by exact_mod_cast (show 1<n by omega))) (Real.log_pos (by norm_num))
    have hf : (bufferCount n : ℝ)≤(n : ℝ)^(1/10 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hp : (n : ℝ)^(1/10 : ℝ)*(n : ℝ)^(9/10 : ℝ)=(n : ℝ) := by
      rw [←Real.rpow_add hnpos]
      norm_num
    calc
      bufferDenominator n≤(n : ℝ)^(1/10 : ℝ)*(Real.log (n : ℝ)/Real.log 2)^3/(n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by positivity)) hnpos.le
      _=(n : ℝ)^(1/10 : ℝ)*(Real.log (n : ℝ)/Real.log 2)^3/
          ((n : ℝ)^(1/10 : ℝ)*(n : ℝ)^(9/10 : ℝ)) := by rw [hp]
      _=(Real.log (n : ℝ)/Real.log 2)^3/(n : ℝ)^(9/10 : ℝ) := by
        have ha : (n : ℝ)^(1/10 : ℝ)≠0 := (Real.rpow_pos_of_pos hnpos _).ne'
        field_simp

end HarmonicMeasure.Approximation

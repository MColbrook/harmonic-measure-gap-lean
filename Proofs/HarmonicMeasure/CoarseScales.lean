module

public import HarmonicMeasure.DyadicRadii
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section


/-! The manuscript's literal coarse mesh k_n=2^(-sqrt(n)), including its
positive scale, global upper bound, dyadic comparison, vanishing limit and
exact base-two logarithm. No coarse-scale rate is assumed. -/
noncomputable section
open Filter Set Function
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def coarseMesh (n : ℕ) : NNReal :=
  ⟨(2 : ℝ)^(-Real.sqrt (n : ℝ)),Real.rpow_nonneg (by norm_num) _⟩

 theorem coarseMesh_ne_zero (n : ℕ) : coarseMesh n≠0 := by
  have hp : (0 : ℝ)<(coarseMesh n : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  exact_mod_cast hp.ne'

 theorem coarseMesh_le_one (n : ℕ) : coarseMesh n≤1 := by
  apply NNReal.coe_le_coe.mp
  change (2 : ℝ)^(-Real.sqrt (n : ℝ))≤1
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1 : ℝ)≤2) (neg_nonpos.mpr (Real.sqrt_nonneg (n : ℝ)))

 theorem dyadicRadius_le_coarseMesh (n : ℕ) : dyadicRadius n≤(coarseMesh n : ℝ) := by
  have hsqrt : Real.sqrt (n : ℝ)≤n := by
    apply Real.sqrt_le_self_iff.mpr
    by_cases hn : n=0
    · left;simpa only [hn,Nat.cast_zero]
    · right;exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hdyad : dyadicRadius n=(2 : ℝ)^(-(n : ℝ)) := by
    dsimp only [dyadicRadius]
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,div_pow,one_pow,one_div]
  rw [hdyad]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hsqrt)

 theorem coarseMesh_tendsto_zero :
    Tendsto (fun n => (coarseMesh n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  change Tendsto (fun n : ℕ => (2 : ℝ)^(-Real.sqrt (n : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_def] using
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (tendsto_neg_atTop_atBot.comp hsqrt)

 theorem coarseMesh_log_inverse (n : ℕ) :
    Real.log ((coarseMesh n : ℝ)⁻¹)/Real.log 2=Real.sqrt (n : ℝ) := by
  change Real.log (((2 : ℝ)^(-Real.sqrt (n : ℝ)))⁻¹)/Real.log 2=Real.sqrt (n : ℝ)
  rw [Real.rpow_neg (by norm_num),inv_inv,Real.log_rpow (by norm_num)]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ)<2)).ne']

 theorem coarseMesh_log_normalized_tendsto_zero :
    Tendsto (fun n : ℕ => (Real.log ((coarseMesh n : ℝ)⁻¹)/Real.log 2)/(n : ℝ))
      atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    convert hsqrt.inv_tendsto_atTop using 1
    ext n
    exact Real.sqrt_div_self
  exact hlim.congr (fun n => by rw [coarseMesh_log_inverse])

end HarmonicMeasure.Approximation

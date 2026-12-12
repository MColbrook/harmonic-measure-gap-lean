module

public import HarmonicMeasure.DyadicJumps
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Actual probability of any information increment greater than 3*log_2 n
in the block [n,C0*n) is O(n^-2), hence tends to zero. This sums the proved
actual jump-event estimates and derives the logarithmic threshold identity. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def dyadicLargeJumpEvent (d : ℕ) (μ : Measure (GridSpace d)) (n M : ℕ) : Set (GridSpace d) :=
  ⋃ j∈Finset.Ico n M,{x | 3*Real.log (n : ℝ)/Real.log 2<
    dyadicInformation d (j+1) μ x-dyadicInformation d j μ x}

 theorem measure_union_dyadic_large_jump_le (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (S : Finset ℕ) (γ : ℝ) :
    μ (⋃ j∈S,{x | γ<dyadicInformation d (j+1) μ x-dyadicInformation d j μ x})≤
      (S.card : ℝ≥0∞)*(2 : ℝ≥0∞)^d*ENNReal.ofReal ((2 : ℝ)^(-γ))*μ univ := by
  calc
    _ ≤ ∑ j∈S,μ {x | γ<dyadicInformation d (j+1) μ x-dyadicInformation d j μ x} :=
      measure_biUnion_finset_le _ _
    _ ≤ ∑ _∈S,(2 : ℝ≥0∞)^d*ENNReal.ofReal ((2 : ℝ)^(-γ))*μ univ :=
      Finset.sum_le_sum (fun j _ => measure_dyadicInformation_large_jump_le d j μ γ)
    _ = _ := by simp [mul_assoc]

 theorem exp_negative_three_log_two (n : ℕ) (hn : 0<n) :
    (2 : ℝ)^(-(3*Real.log (n : ℝ)/Real.log 2))=((n : ℝ)^3)⁻¹ := by
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn
  calc
    _ = (n : ℝ)^(-3 : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ)<2),Real.rpow_def_of_pos hnr]
      congr 1
      field_simp
    _ = _ := by rw [Real.rpow_neg hnr.le];norm_num [Real.rpow_ofNat]

 theorem measure_dyadicLargeJumpEvent_le (d C0 n : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (hn : 0<n) :
    μ (dyadicLargeJumpEvent d μ n (C0*n))≤
      ENNReal.ofReal ((C0 : ℝ)*(2 : ℝ)^d*(μ univ).toReal/(n : ℝ)^2) := by
  have hb := measure_union_dyadic_large_jump_le d μ (Finset.Ico n (C0*n))
    (3*Real.log (n : ℝ)/Real.log 2)
  rw [exp_negative_three_log_two n hn] at hb
  have hcard : ((Finset.Ico n (C0*n)).card : ℝ≥0∞)≤((C0*n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show (Finset.Ico n (C0*n)).card≤C0*n by simp)
  have h2 : (2 : ℝ≥0∞)^d=ENNReal.ofReal ((2 : ℝ)^d) := by
    simpa only [ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_pow (by norm_num : (0 : ℝ)≤2) d).symm
  have hnr : (0 : ℝ)<n := by exact_mod_cast hn
  calc
    _ ≤ ((Finset.Ico n (C0*n)).card : ℝ≥0∞)*(2 : ℝ≥0∞)^d*
        ENNReal.ofReal (((n : ℝ)^3)⁻¹)*μ univ := hb
    _ ≤ ((C0*n : ℕ) : ℝ≥0∞)*(2 : ℝ≥0∞)^d*ENNReal.ofReal (((n : ℝ)^3)⁻¹)*μ univ := by
      gcongr
    _ = _ := by
      rw [h2,←ENNReal.ofReal_natCast (C0*n),←ENNReal.ofReal_toReal (measure_ne_top μ univ)]
      rw [←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (by positivity)]
      simp only [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
      congr 1
      push_cast
      field_simp

 theorem measure_dyadicLargeJumpEvent_tendsto_zero (d C0 : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] :
    Tendsto (fun n => μ (dyadicLargeJumpEvent d μ n (C0*n))) atTop (𝓝 0) := by
  let C : ℝ := (C0 : ℝ)*(2 : ℝ)^d*(μ univ).toReal
  have hreal : Tendsto (fun n : ℕ => C/(n : ℝ)^2) atTop (𝓝 0) := by
    have hh := ((tendsto_one_div_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => (1 : ℝ)/(n : ℝ)) atTop (𝓝 0)).pow 2).const_mul C
    simpa only [div_pow,one_pow,mul_zero,zero_pow (by norm_num : (2 : ℕ)≠0),div_eq_mul_inv,one_mul,inv_pow] using hh
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C/(n : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using
      ENNReal.continuous_ofReal.tendsto 0 |>.comp hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact measure_dyadicLargeJumpEvent_le d C0 n μ hn

end HarmonicMeasure.Approximation

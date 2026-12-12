module

public import HarmonicMeasure.DyadicJumps
public import HarmonicMeasure.DyadicSmallMass
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Actual information upper tails for a bounded-carried measure. The explicit
3^d*2^-j bound proves the manuscript's exceptional mass tends to zero; the
O(2^(dj)) cube count and the logarithmic comparison are proved inputs. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem dyadicInformation_gt_imp_small_mass (d j : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (γ : ℝ) (x : GridSpace d) (hp : dyadicMass d j μ x≠0)
    (hj : γ<dyadicInformation d j μ x) :
    dyadicMass d j μ x<ENNReal.ofReal ((2 : ℝ)^(-γ)) := by
  have hpr : 0<(dyadicMass d j μ x).toReal := ENNReal.toReal_pos hp (measure_ne_top μ _)
  have hβ : (0 : ℝ)<2^(-γ) := by positivity
  apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
  dsimp only [dyadicMass] at hpr hj ⊢
  rw [ENNReal.toReal_ofReal hβ.le]
  apply (Real.log_lt_log_iff hpr hβ).mp
  rw [Real.log_rpow (by norm_num : (0 : ℝ)<2)]
  unfold dyadicInformation at hj
  have hh := (lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<2))).mp hj
  dsimp only [dyadicMass] at hh
  linarith

 theorem measure_dyadicInformation_gt_le (d j : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (γ : ℝ) :
    μ {x | γ<dyadicInformation d j μ x}≤
      (((3*2^j)^d : ℕ) : ℝ≥0∞)*ENNReal.ofReal ((2 : ℝ)^(-γ)) := by
  have hsub : ∀ᵐ x ∂μ,x∈{x | γ<dyadicInformation d j μ x} →
      x∈{x | dyadicMass d j μ x<ENNReal.ofReal ((2 : ℝ)^(-γ))} := by
    filter_upwards [ae_dyadicMass_ne_zero d j μ] with x hp
    exact dyadicInformation_gt_imp_small_mass d j μ γ x hp
  exact (measure_mono_ae hsub).trans (measure_small_dyadicMass_le d j μ hcarried _)

 theorem measure_dyadicInformation_gt_dimension_le (d j : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) :
    μ {x | (((d+1)*j : ℕ) : ℝ)<dyadicInformation d j μ x}≤
      ENNReal.ofReal ((3 : ℝ)^d*(2 : ℝ)^(-(j : ℝ))) := by
  have hb := measure_dyadicInformation_gt_le d j μ hcarried (((d+1)*j : ℕ) : ℝ)
  convert hb using 1
  have hn : ENNReal.ofReal ((((3*2^j)^d : ℕ) : ℝ))=(((3*2^j)^d : ℕ) : ℝ≥0∞) := by simp
  rw [←hn,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  rw [mul_pow,←pow_mul,←Real.rpow_natCast (2 : ℝ) (j*d),mul_assoc,
    ←Real.rpow_add (by norm_num : (0 : ℝ)<2)]
  congr 1
  push_cast
  ring

 theorem measure_dyadicInformation_gt_dimension_tendsto_zero (d : ℕ)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ] (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) :
    Tendsto (fun j : ℕ => μ {x | (((d+1)*j : ℕ) : ℝ)<dyadicInformation d j μ x})
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ)^(-(j : ℝ))) atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤1/2)
      (by norm_num : (1/2 : ℝ)<1)
    convert ht using 1
    funext j
    rw [Real.rpow_neg (by norm_num : (0 : ℝ)≤2),Real.rpow_natCast,←inv_pow]
    norm_num
  have hmul : Tendsto (fun j : ℕ => (3 : ℝ)^d*(2 : ℝ)^(-(j : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ((3 : ℝ)^d)
  have hh := ENNReal.continuous_ofReal.tendsto 0 |>.comp hmul
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((3 : ℝ)^d*(2 : ℝ)^(-(j : ℝ))))
      atTop (𝓝 0) := by simpa only [mul_zero,ENNReal.ofReal_zero,Function.comp_def] using hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun j => measure_dyadicInformation_gt_dimension_le d j μ hcarried)

end HarmonicMeasure.Approximation

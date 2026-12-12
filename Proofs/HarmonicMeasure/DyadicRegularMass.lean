module

public import HarmonicMeasure.DyadicRegular
public import HarmonicMeasure.DyadicNesting

@[expose] public section


/-! A genuinely regular point gives the actual dyadic mass inequality printed
in the capacity-rich-scale proof. Zero parent/child atoms are handled by the
proved nesting, before any real logarithm comparison is used. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem dyadicMass_le_of_regular (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (j k : ℕ) (hjk : j≤k) (x : GridSpace d)
    (hx : x∈dyadicRegular d μ t j) :
    dyadicMass d k μ x≤dyadicMass d j μ x*
      ENNReal.ofReal ((2 : ℝ)^(-t*(((k-j : ℕ) : ℝ)))) := by
  have hmono : dyadicMass d k μ x≤dyadicMass d j μ x := dyadicMass_antitone d μ x hjk
  by_cases hp : dyadicMass d j μ x=0
  · have hk : dyadicMass d k μ x=0 := le_antisymm (hmono.trans_eq hp) bot_le
    rw [hp,hk,zero_mul]
  by_cases hk : dyadicMass d k μ x=0
  · rw [hk]
    exact bot_le
  have hpr : 0<(dyadicMass d j μ x).toReal := ENNReal.toReal_pos hp (measure_ne_top μ _)
  have hkr : 0<(dyadicMass d k μ x).toReal := ENNReal.toReal_pos hk (measure_ne_top μ _)
  have hβ : (0 : ℝ)<2^(-t*(((k-j : ℕ) : ℝ))) := by positivity
  have hfin : dyadicMass d j μ x*ENNReal.ofReal ((2 : ℝ)^(-t*(((k-j : ℕ) : ℝ))))≠∞ :=
    ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) hfin).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hβ.le]
  apply (Real.log_le_log_iff hkr (mul_pos hpr hβ)).mp
  rw [Real.log_mul hpr.ne' hβ.ne',Real.log_rpow (by norm_num : (0 : ℝ)<2)]
  have hinfo := hx k hjk
  have hrel : t*(((k-j : ℕ) : ℝ))≤dyadicInformation d k μ x-dyadicInformation d j μ x := by
    rw [Nat.cast_sub hjk]
    dsimp only [dyadicDrift] at hinfo
    linarith
  unfold dyadicInformation at hrel
  rw [←sub_div] at hrel
  have hh := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ)<2))).mp hrel
  dsimp only [dyadicMass] at hh ⊢
  linarith

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.DyadicInformation
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section


/-! The source's information-jump probability estimate for the actual dyadic
partition. Zero cube masses are excluded only on a proved null set; no
strict-positivity assumption on every cube or every sampled point is added. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem measurable_dyadicInformation (d j : ℕ) (μ : Measure (GridSpace d)) :
    Measurable (dyadicInformation d j μ) :=
  ((measurable_dyadicMass d j μ).ennreal_toReal.log.neg).div_const _

 theorem dyadicInformation_jump_imp_bad (d j : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (γ : ℝ) (x : GridSpace d)
    (hp : dyadicMass d j μ x≠0) (hc : dyadicMass d (j+1) μ x≠0)
    (hj : γ<dyadicInformation d (j+1) μ x-dyadicInformation d j μ x) :
    x∈dyadicBadStep d j μ (ENNReal.ofReal ((2 : ℝ)^(-γ))) := by
  let β : ℝ := (2 : ℝ)^(-γ)
  have hβ : 0<β := by dsimp [β];positivity
  have hpr : 0<(dyadicMass d j μ x).toReal := ENNReal.toReal_pos hp (measure_ne_top μ _)
  have hcr : 0<(dyadicMass d (j+1) μ x).toReal := ENNReal.toReal_pos hc (measure_ne_top μ _)
  have ht : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hreal : (dyadicMass d (j+1) μ x).toReal<β*(dyadicMass d j μ x).toReal := by
    apply (Real.log_lt_log_iff hcr (mul_pos hβ hpr)).mp
    rw [Real.log_mul hβ.ne' hpr.ne']
    dsimp [β]
    rw [Real.log_rpow (by norm_num : (0 : ℝ)<2)]
    unfold dyadicInformation at hj
    rw [←sub_div] at hj
    have hh := (lt_div_iff₀ ht).mp hj
    linarith
  have hfin : ENNReal.ofReal β*dyadicMass d j μ x≠∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  apply (mem_dyadicBadStep_iff d j μ (ENNReal.ofReal β) x).mpr
  apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) hfin).mp
  dsimp only [dyadicMass] at hreal ⊢
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hβ.le] using hreal

 theorem measure_dyadicInformation_large_jump_le (d j : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (γ : ℝ) :
    μ {x | γ<dyadicInformation d (j+1) μ x-dyadicInformation d j μ x}≤
      (2 : ℝ≥0∞)^d*ENNReal.ofReal ((2 : ℝ)^(-γ))*μ univ := by
  have hsub : ∀ᵐ x ∂μ,
      x∈{x | γ<dyadicInformation d (j+1) μ x-dyadicInformation d j μ x} →
        x∈dyadicBadStep d j μ (ENNReal.ofReal ((2 : ℝ)^(-γ))) := by
    filter_upwards [ae_dyadicMass_ne_zero d j μ,ae_dyadicMass_ne_zero d (j+1) μ]
      with x hp hc
    exact dyadicInformation_jump_imp_bad d j μ γ x hp hc
  exact (measure_mono_ae hsub).trans (measure_dyadicBadStep_le d j μ _)

end HarmonicMeasure.Approximation

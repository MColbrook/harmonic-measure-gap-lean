module

public import HarmonicMeasure.BrownianKilledAnnulus
public import HarmonicMeasure.AnnularPowerGap

@[expose] public section


/-! A genuine uniform one-annulus capacity lower bound for the actual
Brownian hit before leaving the outer ball. All compact targets, including
empty and polar ones, are covered. The multiplier is exactly four. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_hit_before_outer_ball_lower (d : ℕ) (hd : 3 ≤ d)
    (A : Set (Ambient d)) (hA : IsCompact A) (c : Ambient d)
    {R : ℝ} (hR : 0 < R) (hAball : A⊆Metric.closedBall c (R/4))
    (x : Ambient d) (hx : dist x c=R) :
    (newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2))/2 ≤
      brownianMotionE x {ω | ContinuousPath.exitTime Aᶜ ω <
        ContinuousPath.exitTime (Metric.ball c (4*R)) ω} := by
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,hmass,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd A hA
  letI : IsFiniteMeasure (canonicalCapacitaryMeasure d hd A hA) := hfinite
  have hCapTop : newtonianCapacityOn d A≠∞ := by
    rw [←hmass]
    exact measure_ne_top _ _
  let a := newtonianCoefficient d*newtonianCapacityOn d A
  let b := a/(ENNReal.ofReal (5*R/4))^(d-2)
  let u := a/(ENNReal.ofReal (15*R/4))^(d-2)
  let P := brownianMotionE x {ω | ContinuousPath.exitTime Aᶜ ω <
    ContinuousPath.exitTime (Metric.ball c (4*R)) ω}
  have haTop : a≠∞ := ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd) hCapTop
  have hbTop : b≠∞ := ENNReal.div_ne_top haTop
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have huTop : u≠∞ := ENNReal.div_ne_top haTop
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  have hPTop : P≠∞ := measure_ne_top _ _
  have hRaw := brownian_hit_before_outer_ball_additive d hd A hA c hR hAball x hx
  change b ≤ P+u at hRaw
  have hReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hPTop,huTop⟩) hRaw
  rw [ENNReal.toReal_add hPTop huTop] at hReal
  have h5 : (ENNReal.ofReal (5*R/4)).toReal=5*R/4 := ENNReal.toReal_ofReal (by positivity)
  have h15 : (ENNReal.ofReal (15*R/4)).toReal=15*R/4 := ENNReal.toReal_ofReal (by positivity)
  have h2 : (2 : ENNReal).toReal=2 := by norm_num
  have hReal' : a.toReal/(5*R/4)^(d-2) ≤ P.toReal+a.toReal/(15*R/4)^(d-2) := by
    simpa only [b,u,ENNReal.toReal_div,ENNReal.toReal_pow,h5,h15] using hReal
  have hHalf := annular_power_gap (d-2) (by omega) hR ENNReal.toReal_nonneg hReal'
  change b/2 ≤ P
  apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top hbTop (by norm_num)) hPTop).mp
  simpa only [b,ENNReal.toReal_div,ENNReal.toReal_pow,h5,h2] using hHalf

end HarmonicMeasure.Heat

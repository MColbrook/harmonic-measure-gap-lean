module

public import HarmonicMeasure.DyadicManyRegular
public import HarmonicMeasure.BallGrowthClosed

@[expose] public section


/-! The exact open-ball-growth version of the high-probability regular-level
count. A source C0 satisfying (s-t)*C0>d+2 is genuinely chosen if desired.
Only the harmless fixed ball-growth coefficient changes by the proved 2^s
factor when passing from open balls to closed balls. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem measure_few_dyadicRegular_tendsto_zero_of_open_growth (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (ht : 0<t) (hst : t<s)
    (C0 : ℕ) (hC0 : (s-t)*(C0 : ℝ)>(d : ℝ)+2) :
    Tendsto (fun n : ℕ => μ {x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
      (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)}) atTop (𝓝 0) := by
  exact measure_few_dyadicRegular_tendsto_zero d hd μ (C*(2 : ℝ)^s) s
    (mul_pos hC (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ)<2) s))
    (HarmonicMeasure.Potential.closedBall_growth_of_openBall_growth μ C s hg)
    hcarried t ht hst C0 hC0

 theorem exists_many_regular_dyadic_window (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s))
    (hcarried : ∀ᵐ x ∂μ,‖x‖≤1) (t : ℝ) (ht : 0<t) (hst : t<s) :
    ∃ C0 : ℕ,(s-t)*(C0 : ℝ)>(d : ℝ)+2 ∧
      Tendsto (fun n : ℕ => μ {x | (dyadicRegularCount d μ t n (C0*n) x : ℝ)≤
        (n : ℝ)/(3*Real.log (n : ℝ)/Real.log 2)}) atTop (𝓝 0) := by
  obtain ⟨C0,hC0⟩ := exists_nat_gt (((d : ℝ)+2)/(s-t))
  have hC0' : (s-t)*(C0 : ℝ)>(d : ℝ)+2 := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hst)).mp hC0
    linarith
  exact ⟨C0,hC0',measure_few_dyadicRegular_tendsto_zero_of_open_growth
    d hd μ C s hC hg hcarried t ht hst C0 hC0'⟩

end HarmonicMeasure.Approximation

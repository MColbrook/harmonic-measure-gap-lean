module

public import HarmonicMeasure.MeasureLocalDimension

@[expose] public section


/-! A strict lower exponent of an actual local logarithmic limit gives a
pointwise small-ball growth estimate with coefficient one. -/
noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology ENNReal
namespace HarmonicMeasure

theorem small_ball_growth_of_localLogRatio_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (y : X) {s t : ℝ} (hts : t<s)
    (hLocal : Tendsto (localLogRatio μ y) (𝓝[>] (0 : ℝ)) (𝓝 s)) :
    ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^t) := by
  have hEv : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),t<localLogRatio μ y r ∧ r<1 :=
    (hLocal.eventually (lt_mem_nhds hts)).and
      ((eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r₀,hr₀,hRadius⟩ := Metric.mem_nhdsWithin_iff.mp hEv
  refine ⟨1,r₀,by norm_num,hr₀,?_⟩
  intro r hr hr0
  have hMem : r∈Metric.ball (0 : ℝ) r₀ := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr] using hr0
  have hAt := hRadius ⟨hMem,hr⟩
  have hPow := measure_le_power_of_logRatio_gt (measure_ne_top μ _) hr hAt.2 hAt.1
  simpa only [one_mul,←ENNReal.ofReal_rpow_of_pos hr] using hPow

theorem ae_small_ball_growth_of_ae_localLogRatio_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {s t : ℝ} (hts : t<s)
    (hLocal : ∀ᵐ y ∂μ,Tendsto (localLogRatio μ y) (𝓝[>] (0 : ℝ)) (𝓝 s)) :
    ∀ᵐ y ∂μ,∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^t) :=
  hLocal.mono fun y hy => small_ball_growth_of_localLogRatio_tendsto μ y hts hy

end HarmonicMeasure

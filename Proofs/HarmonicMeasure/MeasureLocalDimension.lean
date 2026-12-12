module

public import HarmonicMeasure.MeasureGrowthExtraction
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-!
# Actual logarithmic local limits and canonical measure dimension

This proves the exact-dimensional case of manuscript equation2.1 using actual
ball masses, pinned Mathlib measure support, and our proved Vitali/growth
foundation over Mathlib dimH. Finite mass and almost-everywhere positive balls
justify the logarithms. Dimension zero and nonzero-measure assumptions are
explicit. The full essential-supremum/liminf identity is not asserted here,
and no exact-dimensionality of equilibrium measures is assumed proved.
-/
noncomputable section
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure

/-- The actual local logarithmic mass ratio. Finite-measure and support lemmas
below justify its use on almost every point without default infinite masses. -/
def localLogRatio {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (x : X) (r : ℝ) : ℝ :=
  Real.log ((μ (ball x r)).toReal) / Real.log r

theorem measure_le_power_of_logRatio_gt {a : ℝ≥0∞} (hat : a ≠ ∞)
    {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : t < Real.log a.toReal / Real.log r) :
    a ≤ (ENNReal.ofReal r)^t := by
  by_cases ha0 : a = 0
  · simp only [ha0, zero_le]
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hlr : Real.log r < 0 := Real.log_neg hr hr1
  have hmul := mul_le_mul_of_nonpos_right h.le hlr.le
  rw [div_mul_cancel₀ _ hlr.ne] at hmul
  have hreal : a.toReal ≤ r^t := by
    rw [← Real.exp_log har, Real.rpow_def_of_pos hr]
    apply Real.exp_le_exp.mpr
    nlinarith [hmul]
  have hcoe := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_rpow_of_pos hr] at hcoe
  exact hcoe

theorem power_lt_measure_of_logRatio_lt {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ∞)
    {r t : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (h : Real.log a.toReal / Real.log r < t) :
    (ENNReal.ofReal r)^t < a := by
  have har : 0 < a.toReal := ENNReal.toReal_pos ha0 hat
  have hlr : Real.log r < 0 := Real.log_neg hr hr1
  have hmul := mul_lt_mul_of_neg_right h hlr
  rw [div_mul_cancel₀ _ hlr.ne] at hmul
  have hreal : r^t < a.toReal := by
    rw [← Real.exp_log har, Real.rpow_def_of_pos hr]
    apply Real.exp_lt_exp.mpr
    nlinarith [hmul]
  have hcoe := (ENNReal.ofReal_lt_ofReal_iff har).mpr hreal
  rw [ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_rpow_of_pos hr] at hcoe
  exact hcoe

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem ae_ball_mass_positive (μ : Measure X) :
    ∀ᵐ x ∂μ, ∀ r : ℝ, 0 < r → 0 < μ (ball x r) := by
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx r hr
  exact (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr)

theorem smallRadius_tendsto_zeroWithin :
    Tendsto smallRadius atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨smallRadius_tendsto_zero,
    Filter.Eventually.of_forall smallRadius_pos⟩

/-- A finite local logarithmic limit gives every strict larger-exponent
Hausdorff upper bound, using the proved Vitali small-ball cover. -/
theorem upperHausdorffDim_le_of_ae_localLogLimit (μ : Measure X) [IsFiniteMeasure μ]
    (s d : ℝ≥0) (hsd : s < d)
    (hlocal : ∀ᵐ x ∂μ, Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))) :
    upperHausdorffDim μ ≤ (d : ℝ≥0∞) := by
  have hsdR : (s : ℝ) < (d : ℝ) := hsd
  have hae : ∀ᵐ x ∂μ, x ∈ growthBadSet μ d := by
    filter_upwards [hlocal, ae_ball_mass_positive μ] with x hx hpos
    have hl := hx.comp smallRadius_tendsto_zeroWithin
    have hev : ∀ᶠ n : ℕ in atTop,
        localLogRatio μ x (smallRadius n) < (d : ℝ) ∧ smallRadius n < 1 :=
      (hl.eventually (gt_mem_nhds hsdR)).and
        (smallRadius_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    change x ∉ ⋃ j : ℕ, radiusGrowthSet μ d j
    intro hxgood
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxgood
    let n := max N j
    have hnn : N ≤ n := le_max_left _ _
    have hjn : j ≤ n := le_max_right _ _
    have hgt : (ENNReal.ofReal (smallRadius n))^(d : ℝ) < μ (ball x (smallRadius n)) :=
      power_lt_measure_of_logRatio_lt (hpos _ (smallRadius_pos n)).ne'
        (measure_ne_top μ _) (smallRadius_pos n) (hN n hnn).2 (hN n hnn).1
    have hle : μ (ball x (smallRadius n)) ≤ (ENNReal.ofReal (smallRadius n))^(d : ℝ) :=
      mem_iInter.mp (mem_iInter.mp hj n) hjn
    exact not_lt_of_ge hle hgt
  have hfull : μ (growthBadSet μ d)ᶜ = 0 := by
    convert (ae_iff.mp hae) using 1
  exact (upperHausdorffDim_le_of_full (growthBadSet_measurable μ d) hfull).trans
    (dimH_growthBadSet_le μ d)


/-- A finite local logarithmic limit gives every strict smaller positive
Hausdorff exponent absolute continuity. -/
theorem absolutelyContinuous_hausdorff_of_ae_localLogLimit (μ : Measure X)
    [IsFiniteMeasure μ] (s t : ℝ≥0) (ht0 : 0 < (t : ℝ)) (hts : t < s)
    (hlocal : ∀ᵐ x ∂μ, Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))) :
    μ ≪ Measure.hausdorffMeasure (t : ℝ) := by
  have htsR : (t : ℝ) < (s : ℝ) := hts
  have hae : ∀ᵐ x ∂μ, x ∈ ⋃ j : ℕ, radiusGrowthSet μ t j := by
    filter_upwards [hlocal] with x hx
    have hl := hx.comp smallRadius_tendsto_zeroWithin
    have hev : ∀ᶠ n : ℕ in atTop,
        (t : ℝ) < localLogRatio μ x (smallRadius n) ∧ smallRadius n < 1 :=
      (hl.eventually (lt_mem_nhds htsR)).and
        (smallRadius_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    obtain ⟨j, hj⟩ := Filter.eventually_atTop.mp hev
    refine mem_iUnion.mpr ⟨j, mem_iInter.mpr (fun n => mem_iInter.mpr (fun hn => ?_))⟩
    exact measure_le_power_of_logRatio_gt (measure_ne_top μ _) (smallRadius_pos n)
      (hj n hn).2 (hj n hn).1
  have hfull : μ (⋃ j : ℕ, radiusGrowthSet μ t j)ᶜ = 0 := by
    convert (ae_iff.mp hae) using 1
  exact absolutelyContinuous_hausdorff_of_countable_scaled_ball_growth μ
    (radiusGrowthSet μ t) (fun j => radiusGrowthSet_measurable μ t j) ht0
    smallRadius (fun _ => (2 : ℝ≥0∞)^(t : ℝ)) smallRadius_pos
    (fun _ => by positivity)
    (fun _ => ENNReal.rpow_ne_top_of_nonneg t.2 (by norm_num)) hfull
    (fun j x hx r hr hrR => radiusGrowthSet_ball_growth μ t j x hx r hr hrR)

theorem le_upperHausdorffDim_of_ae_localLogLimit (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (s t : ℝ≥0) (ht0 : 0 < (t : ℝ)) (hts : t < s)
    (hlocal : ∀ᵐ x ∂μ, Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))) :
    (t : ℝ≥0∞) ≤ upperHausdorffDim μ := by
  exact le_upperHausdorffDim_of_ac_hausdorff (μ := μ) (d := t) hμ
    (absolutelyContinuous_hausdorff_of_ae_localLogLimit μ s t ht0 hts hlocal)

/-- Actual exact dimensionality implies equality with the canonical
Borel-full-carrier upper Hausdorff dimension, including dimension zero. -/
theorem upperHausdorffDim_eq_of_ae_localLogLimit (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (s : ℝ≥0)
    (hlocal : ∀ᵐ x ∂μ, Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))) :
    upperHausdorffDim μ = (s : ℝ≥0∞) := by
  apply le_antisymm
  · by_contra hn
    have hlt : (s : ℝ≥0∞) < upperHausdorffDim μ := lt_of_not_ge hn
    obtain ⟨d, hsd, hddim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hsd' : s < d := by exact_mod_cast hsd
    exact not_lt_of_ge (upperHausdorffDim_le_of_ae_localLogLimit μ s d hsd' hlocal) hddim
  · by_contra hn
    have hlt : upperHausdorffDim μ < (s : ℝ≥0∞) := lt_of_not_ge hn
    obtain ⟨t, hDimt, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have htE : (0 : ℝ≥0∞) < t := lt_of_le_of_lt bot_le hDimt
    have ht0 : 0 < (t : ℝ) := by exact_mod_cast htE
    have hts' : t < s := by exact_mod_cast hts
    exact not_lt_of_ge (le_upperHausdorffDim_of_ae_localLogLimit μ hμ s t ht0 hts' hlocal) hDimt

/-- A nonzero measure is exact dimensional when its actual small-ball logarithmic
ratio converges to the same finite dimension almost everywhere. -/
def IsExactDimensional (μ : Measure X) (s : ℝ≥0) : Prop :=
  μ ≠ 0 ∧ ∀ᵐ x ∂μ, Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 (s : ℝ))

theorem IsExactDimensional.upperHausdorffDim_eq {μ : Measure X} [IsFiniteMeasure μ]
    {s : ℝ≥0} (h : IsExactDimensional μ s) : upperHausdorffDim μ = (s : ℝ≥0∞) :=
  upperHausdorffDim_eq_of_ae_localLogLimit μ h.1 s h.2

end HarmonicMeasure


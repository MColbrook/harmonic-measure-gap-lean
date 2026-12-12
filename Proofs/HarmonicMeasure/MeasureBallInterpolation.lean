module

public import HarmonicMeasure.ShrinkingScales
public import HarmonicMeasure.MeasureLocalDimension

@[expose] public section


/-!
# Discrete mass limits imply actual local logarithmic ball limits

The hypotheses are explicit two-sided ball comparisons for actual positive,
finite masses at genuine decreasing scales. Scale interpolation is proved
from the lower adjacent contraction bound, including the last scale above
the radius. This is a calculus component; the similarity module supplies
the actual masses and comparisons.
-/
noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure
namespace GeometricScales
variable (S : GeometricScales)

theorem quotient_at_scales_tendsto (a : ℕ → ℝ) (idx : ℝ → ℕ)
    (hi : Tendsto idx (𝓝[>] (0 : ℝ)) atTop) {s : ℝ}
    (hlim : Tendsto (fun n : ℕ => a n / Real.log (S.radius n)) atTop (𝓝 s))
    (hscale : Tendsto (fun r : ℝ => Real.log (S.radius (idx r))/Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    Tendsto (fun r : ℝ => a (idx r)/Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  have hp := (hlim.comp hi).mul hscale
  have hp' : Tendsto (fun r : ℝ => (a (idx r)/Real.log (S.radius (idx r)))*
      (Real.log (S.radius (idx r))/Real.log r)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
    simpa only [mul_one, Function.comp_apply] using hp
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), S.radius (idx r)<1 :=
    (S.tendsto_zero.comp hi).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  have hrsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r<1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0<r := self_mem_nhdsWithin
  apply hp'.congr'
  filter_upwards [hsmall,hrsmall,hrpos] with r hρ hr hr0
  have hρlog : Real.log (S.radius (idx r)) ≠ 0 := (Real.log_neg (S.pos _) hρ).ne
  have hrlog : Real.log r ≠ 0 := (Real.log_neg hr0 hr).ne
  field_simp

end GeometricScales

/-- Genuine positive cylinder-mass quotients determine the actual ball quotient. -/
theorem tendsto_localLogRatio_of_mass_scales {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (p : X) (S : GeometricScales) (mass : ℕ → ℝ≥0∞)
    (hpos : ∀ n : ℕ, 0 < (mass n).toReal)
    (hfinite : ∀ n : ℕ, mass n ≠ ∞)
    {C δ : ℝ} (hC : 0<C) (hδ : 0<δ)
    (hlower : ∀ (n : ℕ) {r : ℝ}, S.radius n*C<r → mass n ≤ μ (ball p r))
    (hupper : ∀ (n : ℕ) {r : ℝ}, r≤S.radius n*δ → μ (ball p r)≤mass n)
    {s : ℝ} (hlim : Tendsto (fun n : ℕ => Real.log (mass n).toReal/Real.log (S.radius n))
      atTop (𝓝 s)) :
    Tendsto (localLogRatio μ p) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  let il : ℝ → ℕ := fun r => S.index (r/C)
  let iu : ℝ → ℕ := fun r => S.index (r/δ)-1
  have hll : Tendsto (fun r : ℝ => Real.log (mass (il r)).toReal / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 s) :=
    S.quotient_at_scales_tendsto _ il (S.index_div_tendsto_atTop hC) hlim
      (S.log_radius_index_div_ratio_tendsto hC)
  have hlu : Tendsto (fun r : ℝ => Real.log (mass (iu r)).toReal / Real.log r)
      (𝓝[>] (0 : ℝ)) (𝓝 s) :=
    S.quotient_at_scales_tendsto _ iu (S.previous_index_div_tendsto_atTop hδ) hlim
      (S.log_radius_previous_index_div_ratio_tendsto hδ)
  have hrpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0<r := self_mem_nhdsWithin
  have hrsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r<min 1 (δ*S.radius 0) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (by norm_num) (mul_pos hδ (S.pos 0))))
  have hb : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      Real.log (mass (iu r)).toReal/Real.log r ≤ localLogRatio μ p r ∧
      localLogRatio μ p r ≤ Real.log (mass (il r)).toReal/Real.log r := by
    filter_upwards [hrpos,hrsmall] with r hr hsmall
    have hlr : S.radius (il r)*C<r := by
      apply (lt_div_iff₀ hC).mp
      exact S.radius_index_lt (r/C) (div_pos hr hC)
    have hru : r≤S.radius (iu r)*δ := by
      have hr0 : r/δ≤S.radius 0 := by
        apply (div_le_iff₀ hδ).mpr
        nlinarith [hsmall.trans_le (min_le_right 1 (δ*S.radius 0))]
      have hb := (S.radius_previous_index_bounds (r/δ) (div_pos hr hδ) hr0).1
      apply (div_le_iff₀ hδ).mp
      exact hb
    have hlm := hlower (il r) hlr
    have hum := hupper (iu r) hru
    have hlowR := ENNReal.toReal_mono (measure_ne_top μ _) hlm
    have hupR := ENNReal.toReal_mono (hfinite _) hum
    have hballpos : 0 < (μ (ball p r)).toReal := (hpos (il r)).trans_le hlowR
    have hlLog := Real.log_le_log (hpos (il r)) hlowR
    have huLog := Real.log_le_log hballpos hupR
    have hlogr : Real.log r < 0 := Real.log_neg hr (hsmall.trans_le (min_le_left _ _))
    constructor
    · exact mul_le_mul_of_nonpos_right huLog (inv_nonpos.mpr hlogr.le)
    · exact mul_le_mul_of_nonpos_right hlLog (inv_nonpos.mpr hlogr.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlu hll
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end HarmonicMeasure

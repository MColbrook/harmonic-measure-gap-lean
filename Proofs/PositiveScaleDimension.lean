module

public import PositiveScaleSystem
public import HarmonicMeasure.MeasureLocalDimension
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Restrict

@[expose] public section


/-! Actual small-ball logarithmic limits and exact dimension under a fixed
positive scaling. The exact preimage-ball equation proves the local result;
measurable-embedding transport handles almost-everywhere limits. Fixed-map
weak probability convergence is Mathlib's actual continuous mapping theorem. -/
noncomputable section
open Set Function Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

theorem positiveScale_preimage_ball (r : ℝ) (hr : 0 < r) (x : X) (ρ : ℝ) :
    (fun y : X => r • y) ⁻¹' ball (r • x) ρ=ball x (ρ/r) := by
  ext y
  simp only [mem_preimage, mem_ball, dist_smul₀, Real.norm_of_nonneg hr.le]
  rw [lt_div_iff₀ hr, mul_comm r (dist y x)]

theorem positiveScale_map_ball (μ : Measure X) (r : ℝ) (hr : 0 < r) (x : X) (ρ : ℝ) :
    (Measure.map (fun y : X => r • y) μ) (ball (r • x) ρ)=μ (ball x (ρ/r)) := by
  rw [Measure.map_apply (by fun_prop : Measurable (fun y : X => r • y)) measurableSet_ball,
    positiveScale_preimage_ball r hr x ρ]

theorem positiveScale_localLogLimit (μ : Measure X) (r : ℝ) (hr : 0 < r)
    (x : X) (s : ℝ)
    (hlim : Tendsto (localLogRatio μ x) (𝓝[>] (0 : ℝ)) (𝓝 s)) :
    Tendsto (localLogRatio (Measure.map (fun y : X => r • y) μ) (r • x))
      (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  have hPos : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  have hDiv : Tendsto (fun ρ : ℝ => ρ/r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h0 : Tendsto (fun ρ : ℝ => ρ/r) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa only [id_eq, zero_div] using (continuous_id.tendsto (0 : ℝ)).div_const r
      exact h0.mono_left nhdsWithin_le_nhds
    · exact hPos.mono (fun _ hρ => div_pos hρ hr)
  have hInv : Tendsto (fun ρ : ℝ => (Real.log ρ)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero
  have hCorrection : Tendsto (fun ρ : ℝ => Real.log r/Real.log ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul (Real.log r)
  have hFactor : Tendsto (fun ρ : ℝ => Real.log (ρ/r)/Real.log ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hBase : Tendsto (fun ρ : ℝ => 1-Real.log r/Real.log ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hCorrection
    apply hBase.congr'
    filter_upwards [hPos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ)<1))]
      with ρ hρ hρ1
    rw [Real.log_div hρ.ne' hr.ne']
    field_simp [(Real.log_neg hρ hρ1).ne]
  have hProduct := (hlim.comp hDiv).mul hFactor
  simp only [mul_one] at hProduct
  apply hProduct.congr'
  filter_upwards [hPos, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ)<1))]
    with ρ hρ hρr hρ1
  change localLogRatio μ x (ρ/r)*(Real.log (ρ/r)/Real.log ρ)=
    localLogRatio (Measure.map (fun y : X => r • y) μ) (r • x) ρ
  simp only [localLogRatio, positiveScale_map_ball μ r hr x ρ]
  have hu : 0 < ρ/r := div_pos hρ hr
  have hu1 : ρ/r < 1 := (div_lt_one hr).2 hρr
  field_simp [(Real.log_neg hu hu1).ne, (Real.log_neg hρ hρ1).ne]

theorem IsExactDimensional.map_positiveScale {μ : Measure X} [IsFiniteMeasure μ]
    {s : ℝ≥0} (h : IsExactDimensional μ s) (r : ℝ) (hr : 0 < r) :
    IsExactDimensional (Measure.map (fun y : X => r • y) μ) s := by
  constructor
  · exact (Measure.map_ne_zero_iff (by fun_prop : Measurable (fun y : X => r • y)).aemeasurable).2 h.1
  · have hEmbed : MeasurableEmbedding (fun y : X => r • y) :=
      (Homeomorph.smulOfNeZero r hr.ne').isClosedEmbedding.measurableEmbedding
    rw [hEmbed.ae_map_iff]
    exact h.2.mono (fun x hx => positiveScale_localLogLimit μ r hr x s hx)

theorem positiveScale_tendsto_probability {α : Type*} {F : Filter α}
    (μn : α → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (hlim : Tendsto μn F (𝓝 μ)) (r : ℝ) :
    Tendsto (fun n => (μn n).map (fun x : X => r • x)) F
      (𝓝 (μ.map (fun x : X => r • x))) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μn μ hlim (by fun_prop)

end HarmonicMeasure

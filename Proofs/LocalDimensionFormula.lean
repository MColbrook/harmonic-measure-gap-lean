module

public import LocalLiminfGrowth
public import HarmonicMeasure.MeasureGrowthScaled

@[expose] public section


/-! Essential-supremum formula for actual measure Hausdorff dimension.
The local dimension is the literal all-radius extended logarithmic liminf
from LocalLiminfGrowth. Existing Vitali/Hausdorff growth proofs are reused
with attribution to this project's separately reviewed measure foundations. -/
noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology ENNReal NNReal
namespace HarmonicMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem radiusGrowthSet_null_of_upperHausdorffDim_lt
    (μ : Measure X) [IsFiniteMeasure μ] (t : ℝ≥0)
    (ht : upperHausdorffDim μ<(t : ℝ≥0∞)) (j : ℕ) : μ (radiusGrowthSet μ t j)=0 := by
  have ht0 : 0<(t : ℝ) := by
    have h : (0 : ℝ≥0∞)<t := (show (0 : ℝ≥0∞)≤upperHausdorffDim μ from bot_le).trans_lt ht
    exact_mod_cast h
  let F := radiusGrowthSet μ t j
  have hF : MeasurableSet F := radiusGrowthSet_measurable μ t j
  have hac : μ.restrict F≪Measure.hausdorffMeasure (t : ℝ) :=
    absolutelyContinuous_hausdorff_of_scaled_ball_growth μ F hF ht0 (smallRadius_pos j)
      (by positivity : (2 : ℝ≥0∞)^(t : ℝ)≠0)
      (ENNReal.rpow_ne_top_of_nonneg t.coe_nonneg (by norm_num))
      (radiusGrowthSet_ball_growth μ t j)
  obtain ⟨S,hS,hFull,hDim⟩ := exists_full_carrier_dim_eq μ
  have hZero : μ (S∩F)=0 := by
    have hz := measure_zero_of_dimH_lt hac (hDim ▸ ht)
    simpa only [Measure.restrict_apply hS] using hz
  have hCover : F⊆(S∩F)∪Sᶜ := by
    intro x hx
    by_cases hxs : x∈S
    · exact Or.inl ⟨hxs,hx⟩
    · exact Or.inr hxs
  exact measure_mono_null hCover (measure_union_null hZero hFull)

theorem upperHausdorffDim_eq_essSup_lowerLocalDimension
    (μ : Measure X) [IsFiniteMeasure μ] :
    upperHausdorffDim μ=essSup (lowerLocalDimension μ) μ := by
  apply le_antisymm
  · by_contra hn
    have hlt : essSup (lowerLocalDimension μ) μ<upperHausdorffDim μ := lt_of_not_ge hn
    obtain ⟨t,hEssT,hTDim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    obtain ⟨j,hPos⟩ := exists_positive_radiusGrowthSet μ t hTDim
    have hNot : ∀ᵐ x ∂μ,x∉radiusGrowthSet μ t j := by
      filter_upwards [ae_ball_mass_positive μ,ENNReal.ae_le_essSup (lowerLocalDimension μ)] with x hBalls hEss
      intro hx
      have hLower := radiusGrowthSet_le_lowerLocalDimension μ t j x hx hBalls
      exact not_lt_of_ge (hLower.trans hEss) hEssT
    exact hPos (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hNot)
  · by_contra hn
    have hlt : upperHausdorffDim μ<essSup (lowerLocalDimension μ) μ := lt_of_not_ge hn
    obtain ⟨t,hDimT,hTEss⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hUnion : μ (⋃ j : ℕ,radiusGrowthSet μ t j)=0 :=
      measure_iUnion_null (radiusGrowthSet_null_of_upperHausdorffDim_lt μ t hDimT)
    have hNot : ∀ᵐ x ∂μ,x∉⋃ j : ℕ,radiusGrowthSet μ t j := by
      simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hUnion
    have hAE : ∀ᵐ x ∂μ,lowerLocalDimension μ x≤(t : ℝ≥0∞) := by
      filter_upwards [hNot] with x hx
      by_contra hn
      exact hx (mem_some_radiusGrowthSet_of_lt_lowerLocalDimension μ x t (lt_of_not_ge hn))
    exact not_lt_of_ge (essSup_le_of_ae_le (t : ℝ≥0∞) hAE) hTEss

end HarmonicMeasure

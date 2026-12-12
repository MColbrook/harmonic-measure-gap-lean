module

public import HarmonicMeasure.MatchedApproximationDimension
public import HarmonicMeasure.SourceGrowthCertifiedBuffers

@[expose] public section


/-! From the actual source Hausdorff dimension, the compact positive growth
set, its positive mass, both original growth bounds and rich coefficient are
chosen BEFORE every bandwidth. Each resulting family is genuinely built by
the Brownian/entropy construction; no approximation conclusion is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 600000

 theorem exists_rich_normalized_dimensional_families
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (s : NNReal)
    (hqs : ((d-2 : ℕ) : ℝ) < (s : ℝ))
    (hsdim : (s : ENNReal) < HarmonicMeasure.upperHausdorffDim
      (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))) :
    ∃ M0 : ℝ,0 < M0 ∧ ∀ η : ℝ,0 < η →
      Nonempty (NormalizedDimensionalApproximation d hd E hE hcapE (s : ℝ) (4*(s : ℝ)*η/M0)) := by
  let μ := canonicalEquilibriumProbability d hd E hE hcapE
  have hFull : (μ : Measure (GridSpace d)) Eᶜ=0 :=
    canonicalEquilibriumProbability_carried d hd E hE hcapE
  have hUnit : ∀ x∈E,‖x‖ ≤ 1 := fun x hx => (hz x hx).trans (by norm_num)
  obtain ⟨F,hF,hFE,hFmass,R,hR,hLocal,Cg,hCg,hGrowth,t,C0,hqt,hts,hC0,hGap,c,hc,G,hG,hMiss,hFamilies⟩ :=
    exists_original_measure_growth_certified_buffers d hd (μ : Measure (GridSpace d)) E hE hFull hUnit s hqs hsdim
  refine ⟨(μ : Measure (GridSpace d)).real F,ENNReal.toReal_pos hFmass (measure_ne_top _ _),?_⟩
  intro η hη
  obtain ⟨C⟩ := hFamilies η hη
  exact C.exists_normalized_dimensional_approximation hd E F hE hcapE hz hF hFE hFmass
    (s : ℝ) Cg s.coe_nonneg hCg hGrowth c η hc hη.le G (fun n => (hG n).2) hC0

end HarmonicMeasure.Approximation

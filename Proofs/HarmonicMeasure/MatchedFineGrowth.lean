module

public import HarmonicMeasure.MatchedFineLocalization
public import HarmonicMeasure.SphereSourceGrowth

@[expose] public section


/-! A single actual Brownian event-numerator growth constant is chosen from
the fixed source BEFORE all physical stages, bandwidths, radii, assignments
and fine labels. This is the genuine mass bound used by entropy witnesses. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem exists_uniform_matched_fine_hit_growth_constant
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hEB : E⊆Metric.ball 0 (2 : ℝ))
    (hcap : newtonianCapacityOn d E≠0) (F : Set (GridSpace d)) (hF : MeasurableSet F)
    (C0 s : ℝ) (hC0 : 0 < C0)
    (hGrowth : ∀ x r,0 < r →
      (canonicalEquilibriumProbability d hd E hE hcap : Measure (GridSpace d)).real (F∩Metric.ball x r)
        ≤ C0*r^s) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    ∃ B : ℝ,0 < B ∧ ∀ (n M bw J N : ℕ) (μ : Measure (GridSpace d))
      (G : Set (GridSpace d)) (w : ℝ)
      (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
      (D : Set (GridSpace d)) (δ : ℝ) (k : NNReal) (hk0 : k≠0)
      (Q : FiniteMeshAssignment E D k) (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
      (L : NNReal) (hL : (4 : NNReal) ≤ L)
      (e : Fin Q.card ≃ ApproximationIndex E F J C.middle (physicalBandMesh n M bw) δ k)
      (hCentre : ∀ a,Q.centre a=approximationCentre E F J C.middle (physicalBandMesh n M bw) δ k (e a))
      (hMesh : ∀ a,Q.mesh a=approximationMesh E F J C.middle (physicalBandMesh n M bw) δ k (e a))
      (i : Fin J) (v : fineSites E (extendBandSets J C.middle)
        (extendBandMesh J (physicalBandMesh n M bw)) i.val),
      let S := Q.system hk hz L hL
      ν.real (physicalMatchingEvent C F L ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor∩
        selfSimilarFirstPieceEvent S (e.symm (Sum.inl ⟨i,v⟩))) ≤
          B*(physicalBandLargeRadius n bw i)^s := by
  intro ν
  obtain ⟨B,hB,hBound⟩ := exists_sphere_restricted_growth_constant d hd E hE hEB hcap F hF C0 s hC0 hGrowth
  refine ⟨B,hB,?_⟩
  intro n M bw J N μ G w C D δ k hk0 Q hk hz L hL e hCentre hMesh i v S
  exact (measureReal_mono
    (physicalMatchingEvent_inter_reindexed_fine_subset_source_ball C F D δ k hk0 Q hk hz
      L hL e hCentre hMesh i v)).trans
    (hBound (v : GridSpace d) (physicalBandLargeRadius n bw i) (dyadicRadius_pos _))

end HarmonicMeasure.Heat

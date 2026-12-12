module

public import HarmonicMeasure.CertificateSelectedLevels
public import HarmonicMeasure.CertifiedFineBallCover

@[expose] public section


/-! All source-cover and mesh-radius inputs to the trimmed Brownian crossing
estimate are derived from the actual physical certificate and fine sites. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.trimmed_band_inputs
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (y : GridSpace d) (z : C.classes i)
    (hy : y∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : y∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple)) :
    let a := (C.radii i).selectedLevel z ((C.radii i).triple+1)
    let b := (C.radii i).selectedLevel z (C.radii i).triple
    ENNReal.ofReal w ≤ ∑ j∈Finset.Icc a b,normalizedCapacityTerm d E (z : GridSpace d) 1 j ∧
      (∀ j∈Finset.Icc (a+6) (b-6),∀ x∈E∩Metric.closedBall (z : GridSpace d) (dyadicRadius j),
        ∃ v∈fineSites E (extendBandSets J C.middle)
          (extendBandMesh J (physicalBandMesh n M bw)) i.val,
          dist x v ≤ physicalBandSmallRadius n M bw i) ∧
      ∀ j∈Finset.Icc (a+6) (b-6),
        2*physicalBandSmallRadius n M bw i ≤ dyadicRadius j := by
  intro a b
  have hTotal := (C.radii i).capacity_between_selectedLevels z
    (C.radii i).triple ((C.radii i).triple+1) (by omega)
    (by have := (C.radii i).triple_lt;omega)
  have hMesh : physicalBandSmallRadius n M bw i ≤ dyadicRadius b := by
    simpa only [b,←CapacityRadiusCertificate.radius_eq_dyadic_selectedLevel] using
      C.radius_ge_physical_small i z (C.radii i).triple
  have hCover := C.fineSites_cover_middle_ball hd hE hDw hA F i y z hy hyBall
  refine ⟨hTotal,?_,?_⟩
  · intro j hj x hx
    have hb := (trimmed_dyadic_radius_bounds a b j _ hj hMesh).1
    have hball : x∈E∩Metric.closedBall (z : GridSpace d)
        ((C.radii i).radius z ((C.radii i).triple+1)/2) := by
      refine ⟨hx.1,?_⟩
      apply Metric.closedBall_subset_closedBall _ hx.2
      simpa only [a,CapacityRadiusCertificate.radius_eq_dyadic_selectedLevel] using hb
    exact hCover x hball
  · intro j hj
    exact (trimmed_dyadic_radius_bounds a b j _ hj hMesh).2

end HarmonicMeasure.Approximation

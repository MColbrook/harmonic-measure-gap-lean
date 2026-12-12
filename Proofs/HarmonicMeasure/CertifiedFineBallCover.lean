module

public import HarmonicMeasure.CapacityRadiusGeometry
public import HarmonicMeasure.FineBufferBallCover
public import HarmonicMeasure.PhysicalFineSites

@[expose] public section


/-! The retained physical certificate actually supplies the full fine-net
cover of the source ball around each selected middle radius. No local
covering or availability conclusion is an input. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.fineSites_cover_middle_ball
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (y : GridSpace d) (z : C.classes i)
    (hy : y∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : y∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple)) :
    ∀ x∈E∩Metric.closedBall (z : GridSpace d)
        ((C.radii i).radius z ((C.radii i).triple+1)/2),
      ∃ v∈fineSites E (extendBandSets J C.middle)
        (extendBandMesh J (physicalBandMesh n M bw)) i.val,
        dist x v ≤ physicalBandSmallRadius n M bw i := by
  have hBuffers := C.hasBandBuffers hd hDw
  rcases hBuffers with ⟨_,_,_,hGeom⟩
  have hBuffer (k : Fin J) : ∀ v∈C.middle k,∀ u,u∉C.outer k →
      ((2 : ℝ)^(w/capacityWeightBound d)-1)*
        (physicalBandMesh n M bw k : ℝ) ≤ dist u v := by
    obtain ⟨_,_,_,_,_,_,_,_,hbuf⟩ := hGeom k
    exact hbuf
  have hOrder : ∀ k j : Fin J,j < k →
      physicalBandLargeRadius n bw k ≤ (physicalBandMesh n M bw j : ℝ) := by
    intro k j hj
    exact physicalBand_radius_order n M bw hj
  have hGap : 2*(C.radii i).radius z (C.radii i).triple ≤
      (C.radii i).radius z ((C.radii i).triple+1) :=
    (C.radii i).two_mul_radius_le_successor z _
      (by have := (C.radii i).triple_lt;omega) (by linarith only [hA])
  have hRb : (C.radii i).radius z ((C.radii i).triple+1) ≤
      physicalBandLargeRadius n bw i :=
    ((C.radii i).radius_bounds_extended z _).2.2
  have hInV : Metric.ball (z : GridSpace d)
      ((C.radii i).radius z ((C.radii i).triple+1))⊆C.middle i := by
    intro x hx
    exact mem_iUnion.mpr ⟨z,hx⟩
  exact fineSites_cover_ball_of_bufferTrim_class J E hE.totallyBounded F
    C.inner C.middle C.outer (physicalBandMesh n M bw)
    (physicalBandMesh_ne_zero n M bw) (physicalBandLargeRadius n bw)
    hOrder ((2 : ℝ)^(w/capacityWeightBound d)) hA hBuffer i y z _ _
    hy hyBall hGap hRb hInV

end HarmonicMeasure.Approximation

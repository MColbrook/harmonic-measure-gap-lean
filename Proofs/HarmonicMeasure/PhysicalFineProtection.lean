module

public import HarmonicMeasure.FinePieceGeometry
public import HarmonicMeasure.ProtectedBallGeometry
public import HarmonicMeasure.AffinePieceBounds
public import HarmonicMeasure.PhysicalMeshBounds

@[expose] public section


/-! Only the retained fine class can meet its protected CLOSED middle-half
ball. Earlier buffer distances and actual removal of earlier middle regions
exclude all other fine classes, using literal affine image radii. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.protected_ball_disjoint_other_fine_classes
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (y : GridSpace d) (z : C.classes i)
    (hy : y∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : y∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple))
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d))
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ)) :
    ∀ j : Fin J,j≠i → Disjoint (C.finePieceUnion j L hL K)
      (Metric.closedBall (z : GridSpace d) ((C.radii i).radius z ((C.radii i).triple+1)/2)) := by
  let r := (C.radii i).radius z (C.radii i).triple
  let R := (C.radii i).radius z ((C.radii i).triple+1)
  have hr : 0 < r := ((C.radii i).radius_bounds_extended z _).1
  have hGap : 2*r ≤ R := (C.radii i).two_mul_radius_le_successor z _
    (by have := (C.radii i).triple_lt;omega) (by linarith only [hA])
  have hRb : R ≤ physicalBandLargeRadius n bw i :=
    ((C.radii i).radius_bounds_extended z _).2.2
  have hMeshR : physicalBandSmallRadius n M bw i ≤ r :=
    C.radius_ge_physical_small i z _
  have hGeom := (C.hasBandBuffers hd hDw).2.2.2
  intro j hji
  apply Set.disjoint_left.mpr
  intro x hx hxb
  obtain ⟨v,u,hu,hux⟩ := mem_iUnion.mp hx
  have hOff := affineDilation_ball_offset_le_quarter_mesh (v : GridSpace d)
    (physicalBandMesh n M bw j) L (physicalBandMesh_ne_zero n M bw j) hL (hKball hu)
  rw [hux] at hOff
  have hCentre : (v : GridSpace d)∈C.middle j := by
    have hb := (fineSites_subset_available E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) j.val v.property).1.2
    simpa only [extendBandSets,dite_eq_left j.isLt] using hb
  rcases lt_or_gt_of_ne hji with hj | hj
  · have hyOut := leastCoverClass_outside_earlier_outer J F C.inner C.outer i j hj y hy
    obtain ⟨_,_,_,_,_,_,_,_,hBuffer⟩ := hGeom j
    have hBuf := hBuffer v hCentre y hyOut
    have hRh : R ≤ physicalBandSmallRadius n M bw j :=
      hRb.trans (physicalBand_radius_order n M bw hj)
    have hDist := protected_ball_earlier_distance (z : GridSpace d) y x v r R
      (physicalBandSmallRadius n M bw j) ((2 : ℝ)^(w/capacityWeightBound d))
      hyBall hxb hGap hRh hA hBuf
    have hp : (0 : ℝ) ≤ physicalBandSmallRadius n M bw j := (dyadicRadius_pos _).le
    change dist x (v : GridSpace d) ≤ physicalBandSmallRadius n M bw j/4 at hOff
    linarith only [hOff,hDist,hp]
  · have hAvail := fineSites_subset_available E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) j.val v.property
    have hvOutside : (v : GridSpace d)∉C.middle i := by
      intro hv
      have hvNat : (v : GridSpace d)∈extendBandSets J C.middle i.val := by
        simpa only [extendBandSets,dite_eq_left i.isLt] using hv
      exact hAvail.2 (mem_iUnion.mpr ⟨⟨i.val,hj⟩,Or.inl hvNat⟩)
    have hvBall : (v : GridSpace d)∉Metric.ball (z : GridSpace d) R := by
      intro hv
      exact hvOutside (mem_iUnion.mpr ⟨z,hv⟩)
    have hOrder : physicalBandSmallRadius n M bw j ≤ physicalBandSmallRadius n M bw i := by
      exact_mod_cast physicalBandMesh_antitone n M bw hj.le
    have hSmall : 2*(physicalBandSmallRadius n M bw j/4) < R := by
      linarith only [hOrder,hMeshR,hGap,hr]
    change dist x (v : GridSpace d) ≤ physicalBandSmallRadius n M bw j/4 at hOff
    exact protected_ball_excludes_outer_centre_piece (z : GridSpace d) x v R
      (physicalBandSmallRadius n M bw j/4) hxb hvBall hSmall hOff

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.FinePieceGeometry
public import HarmonicMeasure.AffinePieceBounds

@[expose] public section


/-! Individual actual fine-site pieces have disjoint compact images and a
fixed source middle-ball witness covering the WHOLE piece. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
namespace PhysicalCapacityCertificate
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def fineSitePiece (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d))
    (v : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val) : Set (GridSpace d) :=
  affineDilation (v : GridSpace d) (physicalBandMesh n M bw i/L)
    (div_ne_zero (physicalBandMesh_ne_zero n M bw i)
      (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K

theorem finePieceUnion_eq_iUnion_fineSitePiece
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) :
    C.finePieceUnion i L hL K=⋃ v,C.fineSitePiece i L hL K v := rfl

theorem fineSitePiece_compact
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hK : IsCompact K) (v) :
    IsCompact (C.fineSitePiece i L hL K v) :=
  hK.image (Dilation.lipschitzWith (f := affineDilation (v : GridSpace d)
    (physicalBandMesh n M bw i/L) _)).continuous

theorem fineSitePieces_pairwise_disjoint
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ)) :
    Pairwise (Disjoint on (C.fineSitePiece i L hL K)) := by
  intro v t hvt
  apply Set.disjoint_left.mpr
  intro x hxv hxt
  obtain ⟨u,hu,hux⟩ := hxv
  obtain ⟨a,ha,hax⟩ := hxt
  have hv := affineDilation_ball_offset_le_quarter_mesh (v : GridSpace d)
    (physicalBandMesh n M bw i) L (physicalBandMesh_ne_zero n M bw i) hL (hKball hu)
  have ht := affineDilation_ball_offset_le_quarter_mesh (t : GridSpace d)
    (physicalBandMesh n M bw i) L (physicalBandMesh_ne_zero n M bw i) hL (hKball ha)
  rw [hux] at hv
  rw [hax] at ht
  have hSep := fineSites_separated E (extendBandSets J C.middle)
    (extendBandMesh J (physicalBandMesh n M bw)) i.val v.property t.property
      (fun heq => hvt (Subtype.ext heq))
  have hSep' : (physicalBandMesh n M bw i : ℝ) < dist (v : GridSpace d) (t : GridSpace d) := by
    simpa only [extendBandMesh,dite_eq_left i.isLt] using hSep
  have hTri := dist_triangle (v : GridSpace d) x (t : GridSpace d)
  rw [dist_comm (v : GridSpace d) x] at hTri
  have hpos := (physicalBandMesh n M bw i).coe_nonneg
  linarith only [hv,ht,hSep',hTri,hpos]

theorem exists_middle_ball_containing_fineSitePiece
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (i : Fin J) (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (K : Set (GridSpace d)) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (v : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val) :
    ∃ z : C.classes i,C.fineSitePiece i L hL K v⊆Metric.ball (z : GridSpace d)
      (2*(C.radii i).radius z ((C.radii i).triple+1)) := by
  have hCentre : (v : GridSpace d)∈C.middle i := by
    have hb := (fineSites_subset_available E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val v.property).1.2
    simpa only [extendBandSets,dite_eq_left i.isLt] using hb
  obtain ⟨z,hz⟩ := mem_iUnion.mp hCentre
  refine ⟨z,?_⟩
  intro x hx
  obtain ⟨u,hu,hux⟩ := hx
  have hOff := affineDilation_ball_offset_le_quarter_mesh (v : GridSpace d)
    (physicalBandMesh n M bw i) L (physicalBandMesh_ne_zero n M bw i) hL (hKball hu)
  rw [hux] at hOff
  have hMesh := C.radius_ge_physical_small i z ((C.radii i).triple+1)
  have hR := ((C.radii i).radius_bounds_extended z ((C.radii i).triple+1)).1
  have hzDist := Metric.mem_ball.mp hz
  have ht := dist_triangle x (v : GridSpace d) (z : GridSpace d)
  apply Metric.mem_ball.mpr
  change dist x (v : GridSpace d) ≤ physicalBandSmallRadius n M bw i/4 at hOff
  linarith only [hOff,hMesh,hR,hzDist,ht]

end PhysicalCapacityCertificate
end HarmonicMeasure.Approximation

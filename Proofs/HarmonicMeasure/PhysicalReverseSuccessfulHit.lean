module

public import HarmonicMeasure.FinePieceWitnesses
public import HarmonicMeasure.ShiftedLocalHit

@[expose] public section


/-! A successful source crossing after an actual fine-piece landing gives
the genuine source hit within the explicit universal centre distance 3b. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.successful_source_hit_matches_fine_centre
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hE : IsClosed E) (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (i : Fin J) (z : C.classes i)
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d))
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (v : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val)
    (hPiece : C.fineSitePiece i L hL K v⊆Metric.ball (z : GridSpace d)
      (2*(C.radii i).radius z ((C.radii i).triple+1)))
    (ω : ContinuousPath (GridSpace d)) (t : NNReal)
    (ht : (t : ENNReal) ≤ ContinuousPath.exitTime Eᶜ ω)
    (hLanding : ω t∈C.fineSitePiece i L hL K v)
    (hLocal : ContinuousPath.exitTime Eᶜ (ContinuousPath.shift t ω) ≤
      ContinuousPath.exitTime (Metric.ball (z : GridSpace d)
        ((C.radii i).radius z ((C.radii i).triple+2)/2)) (ContinuousPath.shift t ω))
    (hBall : ContinuousPath.exitTime (Metric.ball (z : GridSpace d)
      ((C.radii i).radius z ((C.radii i).triple+2)/2)) (ContinuousPath.shift t ω) < ⊤) :
    ContinuousPath.exitTime Eᶜ ω < ⊤ ∧
      dist (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) (v : GridSpace d) ≤
        3*physicalBandLargeRadius n bw i := by
  let r := (C.radii i).radius z ((C.radii i).triple+1)
  let R := (C.radii i).radius z ((C.radii i).triple+2)
  have hr : 0 < r := ((C.radii i).radius_bounds_extended z _).1
  have hGap := (C.radii i).radius_successor_gap z ((C.radii i).triple+1)
    (by have := (C.radii i).triple_lt;omega)
  have hFive : 5*r ≤ R :=
    (mul_le_mul_of_nonneg_right hA hr.le).trans hGap
  have hStartSmall := hPiece hLanding
  have hStart : ω t∈Metric.ball (z : GridSpace d) (R/2) :=
    Metric.ball_subset_ball (by
      change 2*r ≤ R/2
      linarith only [hFive,hr]) hStartSmall
  have hLand := global_hit_landing_of_shifted_local_hit E E hE (subset_refl _)
    ω t ht z (R/2) hStart hLocal hBall
  refine ⟨hLand.1,?_⟩
  obtain ⟨u,hu,hux⟩ := hLanding
  have hOff := affineDilation_ball_offset_le_quarter_mesh (v : GridSpace d)
    (physicalBandMesh n M bw i) L (physicalBandMesh_ne_zero n M bw i) hL (hKball hu)
  rw [hux] at hOff
  have hMesh : physicalBandSmallRadius n M bw i ≤ r := C.radius_ge_physical_small i z _
  have hrb : r ≤ physicalBandLargeRadius n bw i :=
    ((C.radii i).radius_bounds_extended z _).2.2
  have hRb : R ≤ physicalBandLargeRadius n bw i :=
    ((C.radii i).radius_bounds_extended z _).2.2
  have hX := Metric.mem_ball.mp hStartSmall
  have hY := Metric.mem_closedBall.mp hLand.2.2
  have hTri1 := dist_triangle (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) (z : GridSpace d) (v : GridSpace d)
  have hTri2 := dist_triangle (z : GridSpace d) (ω t) (v : GridSpace d)
  rw [dist_comm (z : GridSpace d) (ω t)] at hTri2
  change dist (ω t) (v : GridSpace d) ≤ physicalBandSmallRadius n M bw i/4 at hOff
  change dist (ω t) (z : GridSpace d) < 2*r at hX
  change dist (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) (z : GridSpace d) ≤ R/2 at hY
  linarith only [hOff,hMesh,hrb,hRb,hX,hY,hTri1,hTri2,hr]

end HarmonicMeasure.Approximation

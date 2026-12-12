module

public import HarmonicMeasure.PhysicalPieceIdentity
public import HarmonicMeasure.FinePieceWitnesses
public import HarmonicMeasure.ShiftedLocalHit

@[expose] public section


/-! A successful local crossing matches the genuine global first-hit piece
of the retained class, with the explicit n-independent centre constant two.
The physical fixed-point identity is already proved for the constructor. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 600000
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.successful_local_hit_matches_fine_piece
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (z : C.classes i)
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (K : Set (GridSpace d)) (hK : IsCompact K)
    (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ))
    (hFixed : C.allPieceUnion F δ k hk L hL K=K)
    (ω : ContinuousPath (GridSpace d)) (t : NNReal)
    (ht : (t : ENNReal) ≤ ContinuousPath.exitTime Kᶜ ω)
    (hy : ω t∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : ω t∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple))
    (hLocal : ContinuousPath.exitTime (C.finePieceUnion i L hL K)ᶜ (ContinuousPath.shift t ω) ≤
      ContinuousPath.exitTime (Metric.ball (z : GridSpace d)
        ((C.radii i).radius z ((C.radii i).triple+1)/2)) (ContinuousPath.shift t ω))
    (hBall : ContinuousPath.exitTime (Metric.ball (z : GridSpace d)
      ((C.radii i).radius z ((C.radii i).triple+1)/2)) (ContinuousPath.shift t ω) < ⊤) :
    ContinuousPath.exitTime Kᶜ ω < ⊤ ∧
      ∃ v : fineSites E (extendBandSets J C.middle)
          (extendBandMesh J (physicalBandMesh n M bw)) i.val,
        ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈C.fineSitePiece i L hL K v ∧
        dist (ω t) (v : GridSpace d) ≤ 2*physicalBandLargeRadius n bw i := by
  let r := (C.radii i).radius z (C.radii i).triple
  let R := (C.radii i).radius z ((C.radii i).triple+1)
  have hGap : 2*r ≤ R := (C.radii i).two_mul_radius_le_successor z _
    (by have := (C.radii i).triple_lt;omega) (by linarith only [hA])
  have hStart : ω t∈Metric.ball (z : GridSpace d) (R/2) :=
    Metric.ball_subset_ball (by linarith only [hGap]) hyBall
  have hAK : C.finePieceUnion i L hL K⊆K := by
    intro x hx
    rw [←hFixed]
    exact Or.inl (mem_iUnion.mpr ⟨i,hx⟩)
  have hLand := global_hit_landing_of_shifted_local_hit K (C.finePieceUnion i L hL K)
    hK.isClosed hAK ω t ht z (R/2) hStart hLocal hBall
  have hAll : ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)∈C.allPieceUnion F δ k hk L hL K := by
    rw [hFixed]
    exact hLand.2.1
  have hFine := C.allPieceUnion_inter_protected_ball_subset hd hDw hA F i (ω t) z
    hy hyBall δ k L hk hL hnk hδ K hKball ⟨hAll,hLand.2.2⟩
  rw [C.finePieceUnion_eq_iUnion_fineSitePiece] at hFine
  obtain ⟨v,hv⟩ := mem_iUnion.mp hFine
  refine ⟨hLand.1,v,hv,?_⟩
  obtain ⟨u,hu,hux⟩ := hv
  have hOff := affineDilation_ball_offset_le_quarter_mesh (v : GridSpace d)
    (physicalBandMesh n M bw i) L (physicalBandMesh_ne_zero n M bw i) hL (hKball hu)
  rw [hux] at hOff
  have hOffset : dist (ω ((ContinuousPath.exitTime Kᶜ ω).toNNReal)) (v : GridSpace d) ≤
      physicalBandSmallRadius n M bw i := hOff.trans (by
    change physicalBandSmallRadius n M bw i/4 ≤ physicalBandSmallRadius n M bw i
    have hPos : (0 : ℝ) ≤ physicalBandSmallRadius n M bw i := (dyadicRadius_pos _).le
    linarith only [hPos])
  have hRb : R ≤ physicalBandLargeRadius n bw i :=
    ((C.radii i).radius_bounds_extended z _).2.2
  have hhb : physicalBandSmallRadius n M bw i ≤ physicalBandLargeRadius n bw i :=
    (C.radius_ge_physical_small i z 0).trans ((C.radii i).radius_bounds_extended z 0).2.2
  exact protected_ball_piece_centre_distance (z : GridSpace d) (ω t) _ (v : GridSpace d) r R _ _ hyBall hLand.2.2
    hGap hRb hhb hOffset

end HarmonicMeasure.Approximation

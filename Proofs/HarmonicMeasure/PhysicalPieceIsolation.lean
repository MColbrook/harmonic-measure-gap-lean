module

public import HarmonicMeasure.PhysicalCoarseProtection

@[expose] public section


/-! Literal global first-generation fine/coarse unions and their actual
protected-ball isolation. The global IFS identity is supplied by the separately
proved physical reindexing, not encoded as a surrogate target definition. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

def PhysicalCapacityCertificate.allPieceUnion
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (δ : ℝ) (k : NNReal) (hk : k≠0)
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) : Set (GridSpace d) :=
  (⋃ i : Fin J,C.finePieceUnion i L hL K)∪
    ⋃ v : coarseSites E F δ k,affineDilation (v : GridSpace d) (k/L)
      (div_ne_zero hk (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K

theorem PhysicalCapacityCertificate.allPieceUnion_inter_protected_ball_subset
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (y : GridSpace d) (z : C.classes i)
    (hy : y∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : y∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple))
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (K : Set (GridSpace d)) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ)) :
    C.allPieceUnion F δ k hk L hL K∩Metric.closedBall (z : GridSpace d)
      ((C.radii i).radius z ((C.radii i).triple+1)/2)⊆C.finePieceUnion i L hL K := by
  intro x hx
  rcases hx.1 with hFine | hCoarse
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hFine
    by_cases hji : j=i
    · simpa only [hji] using hj
    · exact False.elim (Set.disjoint_left.mp
        (C.protected_ball_disjoint_other_fine_classes hd hDw hA F i y z hy hyBall
          L hL K hKball j hji) hj hx.2)
  · exact False.elim (Set.disjoint_left.mp
      (C.protected_ball_disjoint_coarse_pieces hA F i y z hy hyBall δ k L hk hL hnk hδ K hKball)
        hCoarse hx.2)

end HarmonicMeasure.Approximation

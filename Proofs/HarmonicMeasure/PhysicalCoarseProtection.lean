module

public import HarmonicMeasure.PhysicalFineProtection
public import HarmonicMeasure.CoarseSites

@[expose] public section


/-! Literal coarse pieces cannot meet the retained protected closed ball.
The separation is derived from the actual coarse-site distance to F. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.protected_ball_disjoint_coarse_pieces
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (i : Fin J) (y : GridSpace d) (z : C.classes i)
    (hy : y∈leastCoverClass J (bufferTrim J F C.inner C.outer) C.inner i)
    (hyBall : y∈Metric.ball (z : GridSpace d) ((C.radii i).radius z (C.radii i).triple))
    (δ : ℝ) (k L : NNReal) (hk : k≠0) (hL : (2 : NNReal) ≤ L)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (K : Set (GridSpace d)) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ)) :
    Disjoint (⋃ v : coarseSites E F δ k,affineDilation (v : GridSpace d) (k/L)
      (div_ne_zero hk (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K)
      (Metric.closedBall (z : GridSpace d) ((C.radii i).radius z ((C.radii i).triple+1)/2)) := by
  let r := (C.radii i).radius z (C.radii i).triple
  let R := (C.radii i).radius z ((C.radii i).triple+1)
  have hGap : 2*r ≤ R := (C.radii i).two_mul_radius_le_successor z _
    (by have := (C.radii i).triple_lt;omega) (by linarith only [hA])
  have hRk : R ≤ (k : ℝ) :=
    (((C.radii i).radius_bounds_extended z _).2.2.trans
      (physicalBandLargeRadius_upper n bw i)).trans hnk
  have hyF : y∈F := hy.1.1.1.1
  apply Set.disjoint_left.mpr
  intro x hx hxb
  obtain ⟨v,u,hu,hux⟩ := mem_iUnion.mp hx
  have hOff := affineDilation_ball_offset_le_quarter_mesh (v : GridSpace d) k L hk hL (hKball hu)
  rw [hux] at hOff
  have hOffset : dist x (v : GridSpace d) ≤ (k : ℝ) :=
    hOff.trans (by nlinarith only [k.coe_nonneg])
  have hFar : δ ≤ dist (v : GridSpace d) y :=
    (coarseSites_subset_available E F δ k v.property).2.trans (Metric.infDist_le_dist_of_mem hyF)
  exact protected_ball_excludes_far_centre_piece (z : GridSpace d) y x v r R k δ
    hyBall hxb hGap hRk hδ hFar hOffset

end HarmonicMeasure.Approximation

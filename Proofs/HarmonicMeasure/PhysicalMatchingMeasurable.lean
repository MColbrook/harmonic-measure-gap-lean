module

public import HarmonicMeasure.PhysicalMatchingEvent
public import HarmonicMeasure.FineMatchingMeasurable

@[expose] public section


/-! Measurability of the actual one-event match and a genuine shrinking
neighbourhood bound for all actual fine pieces. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem measurableSet_physicalMatchingEvent
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (F : Set (GridSpace d)) (hF : MeasurableSet F)
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) (hK : IsCompact K) :
    MeasurableSet (physicalMatchingEvent C F L hL K) := by
  have hGeom := (C.hasBandBuffers hd hDw).2.2.2
  have hU (i : Fin J) := ((hGeom i).1).measurableSet
  have hW (i : Fin J) := ((hGeom i).2.2.1).measurableSet
  exact (measurableSet_brownianHitEvent d Eᶜ hE.isClosed.isOpen_compl _
    (measurableSet_bufferTrim J F hF C.inner C.outer hU hW)).inter
      (MeasurableSet.iUnion (fun i => measurableSet_fineClassMatchEvent C hE i L hL K hK))

theorem fine_piece_union_subset_source_neighbourhood
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (hBig : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (F : Set (GridSpace d)) (hGF : G⊆F)
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d))
    (hK : IsCompact K) (hKball : K⊆Metric.closedBall 0 (1/2 : ℝ)) :
    (⋃ i : Fin J,C.finePieceUnion i L hL K)⊆Metric.cthickening (dyadicRadius n) F := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hOuter := (C.finePieceUnion_properties hd hE hDw hBig i L hL K hK hKball).2.1 hi
  obtain ⟨_,_,_,_,_,_,hBound,_,_⟩ := (C.hasBandBuffers hd hDw).2.2.2 i
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hBound hOuter)
  apply mem_cthickening_of_dist_le x (z : GridSpace d) (dyadicRadius n) F
    (hGF ((C.measurable_subset i).2 z.property))
  exact (Metric.mem_ball.mp hz).le.trans
    (dyadicRadius_antitone (by simp only [physicalBandStart];omega))

end HarmonicMeasure.Heat

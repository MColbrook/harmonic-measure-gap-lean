module

public import HarmonicMeasure.PhysicalFineHitReindexing

@[expose] public section


/-! The matching event restricted to an actual physical fine first-piece
has its genuine source hit in F and the corresponding class-scale ball.
Identification of the two existential piece indices follows from actual
IFS disjointness and the proved physical reindexing; it is not assumed. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} [NeZero d] {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem physicalMatchingEvent_inter_reindexed_fine_subset_source_ball
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F D : Set (GridSpace d)) (δ : ℝ) (k : NNReal) (hk0 : k≠0)
    (Q : FiniteMeshAssignment E D k) (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (e : Fin Q.card ≃ ApproximationIndex E F J C.middle (physicalBandMesh n M bw) δ k)
    (hCentre : ∀ a,Q.centre a=approximationCentre E F J C.middle (physicalBandMesh n M bw) δ k (e a))
    (hMesh : ∀ a,Q.mesh a=approximationMesh E F J C.middle (physicalBandMesh n M bw) δ k (e a))
    (i : Fin J) (v : fineSites E (extendBandSets J C.middle)
      (extendBandMesh J (physicalBandMesh n M bw)) i.val) :
    let S := Q.system hk hz L hL
    physicalMatchingEvent C F L ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor∩
        selfSimilarFirstPieceEvent S (e.symm (Sum.inl ⟨i,v⟩))⊆
      brownianHitEvent d Eᶜ (F∩Metric.closedBall (v : GridSpace d) (3*physicalBandLargeRadius n bw i)) := by
  intro S ω hω
  have hSource := physicalMatchingEvent_subset_source C F L
    ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor hω.1
  obtain ⟨j,hj⟩ := mem_iUnion.mp hω.1.2
  obtain ⟨v',hLand,hDist⟩ := hj.2.2
  have hOther : ω∈selfSimilarFirstPieceEvent S (e.symm (Sum.inl ⟨j,v'⟩)) := by
    rw [physicalFinePiece_event_eq_reindexedFirstPieceEvent C F D δ k hk0 Q hk hz L hL
      e hCentre hMesh j v']
    refine ⟨hj.2.1,?_⟩
    simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using hLand
  have hIndex : e.symm (Sum.inl ⟨j,v'⟩)=e.symm (Sum.inl ⟨i,v⟩) := by
    by_contra hNe
    exact Set.disjoint_left.mp (selfSimilarFirstPieceEvents_pairwise_disjoint S hNe) hOther hω.2
  have hRaw := congrArg e hIndex
  simp only [e.apply_symm_apply] at hRaw
  have hSigma := Sum.inl.inj hRaw
  cases hSigma
  refine ⟨hSource.1,hSource.2,?_⟩
  simpa only [Metric.mem_closedBall,ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime]
    using hDist

end HarmonicMeasure.Heat

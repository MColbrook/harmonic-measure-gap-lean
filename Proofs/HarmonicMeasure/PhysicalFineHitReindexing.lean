module

public import HarmonicMeasure.SelfSimilarHitWeights
public import HarmonicMeasure.MeshPieceReindexing
public import HarmonicMeasure.PhysicalIndexIdentity

@[expose] public section


/-! The exact physical fine-site labels are linked to the genuine IFS
first-hit-piece partition, retaining all map values and zero-mass pieces. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} [NeZero d] {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem physicalFinePiece_event_eq_reindexedFirstPieceEvent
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
    selfSimilarFirstPieceEvent S (e.symm (Sum.inl ⟨i,v⟩))=
      brownianHitEvent d S.attractorᶜ (C.fineSitePiece i L
        ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor v) := by
  intro S
  have hMap := Q.maps_eq_reindexed_affine hk hz L hL e
    (approximationCentre E F J C.middle (physicalBandMesh n M bw) δ k)
    (approximationMesh E F J C.middle (physicalBandMesh n M bw) δ k)
    (approximationMesh_ne_zero E F J C.middle (physicalBandMesh n M bw)
      (physicalBandMesh_ne_zero n M bw) δ k hk0) hCentre hMesh (e.symm (Sum.inl ⟨i,v⟩))
  rw [e.apply_symm_apply] at hMap
  change brownianHitEvent d S.attractorᶜ (S.maps (e.symm (Sum.inl ⟨i,v⟩)) '' S.attractor)=_
  rw [hMap]
  rfl

end HarmonicMeasure.Heat

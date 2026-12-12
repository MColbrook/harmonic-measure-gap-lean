module

public import HarmonicMeasure.PhysicalFineHitReindexing

@[expose] public section


/-! The exact finite collection of fine IFS first-piece events equals the
literal class-fine landing event used by the Brownian matching proof. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
variable {d n M bw J N : ℕ} [NeZero d] {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem physicalFineFirstPieceEvents_union
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F D : Set (GridSpace d)) (δ : ℝ) (k : NNReal) (hk0 : k≠0)
    (Q : FiniteMeshAssignment E D k) (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (e : Fin Q.card ≃ ApproximationIndex E F J C.middle (physicalBandMesh n M bw) δ k)
    (hCentre : ∀ a,Q.centre a=approximationCentre E F J C.middle (physicalBandMesh n M bw) δ k (e a))
    (hMesh : ∀ a,Q.mesh a=approximationMesh E F J C.middle (physicalBandMesh n M bw) δ k (e a)) :
    let S := Q.system hk hz L hL
    (⋃ a : Fin Q.card,⋃ (_ha : ∃ i v,e a=Sum.inl ⟨i,v⟩),selfSimilarFirstPieceEvent S a)=
      brownianHitEvent d S.attractorᶜ (⋃ i : Fin J,C.finePieceUnion i L
        ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor) := by
  intro S
  ext ω
  constructor
  · intro hω
    obtain ⟨a,ha⟩ := mem_iUnion.mp hω
    obtain ⟨⟨i,v,hTag⟩,hJ⟩ := mem_iUnion.mp ha
    have hIndex : a=e.symm (Sum.inl ⟨i,v⟩) := by
      apply e.injective
      simpa only [e.apply_symm_apply] using hTag
    rw [hIndex,physicalFinePiece_event_eq_reindexedFirstPieceEvent C F D δ k hk0 Q hk hz L hL
      e hCentre hMesh i v] at hJ
    refine ⟨hJ.1,mem_iUnion.mpr ⟨i,?_⟩⟩
    rw [C.finePieceUnion_eq_iUnion_fineSitePiece]
    exact mem_iUnion.mpr ⟨v,hJ.2⟩
  · intro hω
    obtain ⟨i,hi⟩ := mem_iUnion.mp hω.2
    rw [C.finePieceUnion_eq_iUnion_fineSitePiece] at hi
    obtain ⟨v,hv⟩ := mem_iUnion.mp hi
    apply mem_iUnion.mpr
    refine ⟨e.symm (Sum.inl ⟨i,v⟩),mem_iUnion.mpr ⟨⟨i,v,e.apply_symm_apply _⟩,?_⟩⟩
    rw [physicalFinePiece_event_eq_reindexedFirstPieceEvent C F D δ k hk0 Q hk hz L hL
      e hCentre hMesh i v]
    exact ⟨hω.1,hv⟩

end HarmonicMeasure.Heat

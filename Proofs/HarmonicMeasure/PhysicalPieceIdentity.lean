module

public import HarmonicMeasure.PhysicalPieceIsolation
public import HarmonicMeasure.MeshPieceReindexing

@[expose] public section


/-! The literal physical union is the actual constructed attractor. The
finite physical reindexing preserves all original maps, not just ratios. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.raw_piece_union_eq_allPieceUnion
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (δ : ℝ) (k : NNReal) (hk : k≠0)
    (L : NNReal) (hL : (2 : NNReal) ≤ L) (K : Set (GridSpace d)) :
    let h := physicalBandMesh (J := J) n M bw
    (⋃ a : ApproximationIndex E F J C.middle h δ k,
      affineDilation (approximationCentre E F J C.middle h δ k a)
        (approximationMesh E F J C.middle h δ k a/L)
        (div_ne_zero (approximationMesh_ne_zero E F J C.middle h
          (physicalBandMesh_ne_zero n M bw) δ k hk a)
          (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) '' K)=
      C.allPieceUnion F δ k hk L hL K := by
  intro h
  ext x
  constructor
  · intro hx
    obtain ⟨a,u,hu,hux⟩ := mem_iUnion.mp hx
    rcases a with ⟨i,v⟩ | v
    · exact Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨v,u,hu,hux⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨v,u,hu,hux⟩)
  · intro hx
    rcases hx with hFine | hCoarse
    · obtain ⟨i,hx⟩ := mem_iUnion.mp hFine
      obtain ⟨v,u,hu,hux⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨Sum.inl ⟨i,v⟩,u,hu,hux⟩
    · obtain ⟨v,u,hu,hux⟩ := mem_iUnion.mp hCoarse
      exact mem_iUnion.mpr ⟨Sum.inr v,u,hu,hux⟩

theorem PhysicalCapacityCertificate.allPieceUnion_eq_attractor_of_physical_index
    [NeZero d] (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (F : Set (GridSpace d)) (δ : ℝ) (k : NNReal) (hk0 : k≠0)
    (D : Set (GridSpace d)) (Q : FiniteMeshAssignment E D k)
    (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (e : Fin Q.card ≃ ApproximationIndex E F J C.middle (physicalBandMesh n M bw) δ k)
    (hCentre : ∀ a,Q.centre a=approximationCentre E F J C.middle
      (physicalBandMesh n M bw) δ k (e a))
    (hMesh : ∀ a,Q.mesh a=approximationMesh E F J C.middle
      (physicalBandMesh n M bw) δ k (e a)) :
    C.allPieceUnion F δ k hk0 L ((by norm_num : (2 : NNReal) ≤ 4).trans hL)
      (Q.system hk hz L hL).attractor=(Q.system hk hz L hL).attractor := by
  have h2 : (2 : NNReal) ≤ L := (by norm_num : (2 : NNReal) ≤ 4).trans hL
  have hRaw := C.raw_piece_union_eq_allPieceUnion F δ k hk0 L h2 (Q.system hk hz L hL).attractor
  have hUnion := Q.union_reindexed_pieces_eq_attractor hk hz L hL e
    (approximationCentre E F J C.middle (physicalBandMesh n M bw) δ k)
    (approximationMesh E F J C.middle (physicalBandMesh n M bw) δ k)
    (approximationMesh_ne_zero E F J C.middle (physicalBandMesh n M bw)
      (physicalBandMesh_ne_zero n M bw) δ k hk0) hCentre hMesh
  exact hRaw.symm.trans hUnion

theorem PhysicalCapacityCertificate.physical_assignment_allPieceUnion_eq_attractor
    [NeZero d] (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (F : Set (GridSpace d)) (hF : MeasurableSet F)
    (hFE : F⊆E) (hGF : G⊆F) (hnM : n ≤ M) (hbw : 0 < bw)
    (hDw : capacityWeightBound d ≤ w)
    (hA : 5 ≤ (2 : ℝ)^(w/capacityWeightBound d))
    (δ : ℝ) (k : NNReal) (hk0 : k≠0) (hk : k ≤ 1)
    (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (L : NNReal) (hL : (4 : NNReal) ≤ L) :
    let Q := physicalNearestAssignment d μ E F G hE hF hFE hGF
      J n M bw N hnM hbw ((2 : ℝ)^(w/capacityWeightBound d)) hA
      C.classes C.inner C.middle C.outer (C.hasBandBuffers hd hDw) δ k hnk hδ
    C.allPieceUnion F δ k hk0 L ((by norm_num : (2 : NNReal) ≤ 4).trans hL)
      (Q.system hk hz L hL).attractor=(Q.system hk hz L hL).attractor := by
  intro Q
  obtain ⟨e,hId⟩ := physicalNearestAssignment_index_identity d μ E F G hE hF hFE hGF
    J n M bw N hnM hbw ((2 : ℝ)^(w/capacityWeightBound d)) hA
    C.classes C.inner C.middle C.outer (C.hasBandBuffers hd hDw) δ k hnk hδ
  exact C.allPieceUnion_eq_attractor_of_physical_index F δ k hk0 _ Q hk hz L hL e
    (fun a => (hId a).1) (fun a => (hId a).2)

end HarmonicMeasure.Approximation

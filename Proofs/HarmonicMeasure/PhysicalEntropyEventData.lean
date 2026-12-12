module

public import HarmonicMeasure.PhysicalEntropyIndex
public import HarmonicMeasure.PhysicalFineEventUnion
public import HarmonicMeasure.MatchedFineLocalization

@[expose] public section


/-! All finite stage event/mesh data required by the entropy consumer are
constructed from the genuine physical labels and actual IFS piece events.
The only growth input is the already derived fixed-source hit-ball bound. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
set_option maxHeartbeats 1000000
variable {d n M bw J N : ℕ} [NeZero d] {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem exists_physical_entropy_event_data
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w)
    (hd : 3 ≤ d) (hE : IsCompact E) (hDw : capacityWeightBound d ≤ w)
    (F D : Set (GridSpace d)) (hF : MeasurableSet F) (δ : ℝ)
    (Q : FiniteMeshAssignment E D (coarseMesh n)) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (e : Fin Q.card ≃ ApproximationIndex E F J C.middle (physicalBandMesh n M bw) δ (coarseMesh n))
    (hCentre : ∀ a,Q.centre a=approximationCentre E F J C.middle (physicalBandMesh n M bw) δ (coarseMesh n) (e a))
    (hMesh : ∀ a,Q.mesh a=approximationMesh E F J C.middle (physicalBandMesh n M bw) δ (coarseMesh n) (e a))
    (C0 : ℕ) (hnM : n ≤ M) (hM : M ≤ C0*n) (hbw : 0 < bw) (η : ℝ)
    (hBand : (bw : ℝ) ≤ η*(n : ℝ)+2) (B s : ℝ)
    (hSourceBound : ∀ x b,0 < b →
      (brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)).real
        (brownianHitEvent d Eᶜ (F∩Metric.closedBall x (3*b))) ≤ B*b^s) :
    let S := Q.system (coarseMesh_le_one n) hz L hL
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    let A := physicalMatchingEvent C F L ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor
    let Hfine := brownianHitEvent d S.attractorᶜ (⋃ i : Fin J,C.finePieceUnion i L
      ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor)
    ∃ fine : Finset (Fin Q.card),∃ level scale : Fin Q.card → ℝ,
      MeasurableSet A ∧
      (⋃ a∈fine,selfSimilarFirstPieceEvent S a)=Hfine ∧
      A⊆⋃ a∈fine,selfSimilarFirstPieceEvent S a ∧
      (∀ a∈fine,(n : ℝ) ≤ level a ∧ level a ≤ (C0 : ℝ)*(n : ℝ)) ∧
      (∀ a∈fine,(Q.mesh a : ℝ)=(2 : ℝ)^(-level a)) ∧
      (∀ a∉fine,(Q.mesh a : ℝ)=(2 : ℝ)^(-Real.sqrt (n : ℝ))) ∧
      (∀ a∈fine,0 < scale a) ∧
      (∀ a∈fine,ν.real (A∩selfSimilarFirstPieceEvent S a) ≤ B*(scale a)^s) ∧
      (∀ a∈fine,scale a/(Q.mesh a : ℝ) ≤ (2 : ℝ)^(η*(n : ℝ)+2)) := by
  intro S ν A Hfine
  obtain ⟨fine,level,scale,hFine,hData,hLevel,hFineMesh,hCoarseMesh,hScale,hRatio⟩ :=
    exists_physical_entropy_index_data d n M bw J C0 E F D C.middle δ (coarseMesh n)
      (physicalBandMesh n M bw) Q e hMesh (fun _ => rfl) rfl hnM hM hbw η hBand
  have hUnion : (⋃ a∈fine,selfSimilarFirstPieceEvent S a)=Hfine := by
    calc
      _ = ⋃ a : Fin Q.card,⋃ (_ha : ∃ i v,e a=Sum.inl ⟨i,v⟩),selfSimilarFirstPieceEvent S a := by
        ext ω
        simp only [mem_iUnion,exists_prop,hFine]
      _ = _ := physicalFineFirstPieceEvents_union C F D δ (coarseMesh n) (coarseMesh_ne_zero n)
        Q (coarseMesh_le_one n) hz L hL e hCentre hMesh
  refine ⟨fine,level,scale,measurableSet_physicalMatchingEvent C hd hE hDw F hF L
    ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor S.attractor_compact,hUnion,
    ?_,hLevel,hFineMesh,hCoarseMesh,hScale,?_,hRatio⟩
  · rw [hUnion]
    exact physicalMatchingEvent_subset_fine C F L ((by norm_num : (2 : NNReal) ≤ 4).trans hL) S.attractor
  · intro a ha
    obtain ⟨i,v,hTag,hLev,hSc⟩ := hData a ha
    have hIndex : a=e.symm (Sum.inl ⟨i,v⟩) := by
      apply e.injective
      simpa only [e.apply_symm_apply] using hTag
    rw [hSc,hIndex]
    exact (measureReal_mono (physicalMatchingEvent_inter_reindexed_fine_subset_source_ball
      C F D δ (coarseMesh n) (coarseMesh_ne_zero n) Q (coarseMesh_le_one n) hz L hL
      e hCentre hMesh i v)).trans
      (hSourceBound (v : GridSpace d) (physicalBandLargeRadius n bw i) (dyadicRadius_pos _))

end HarmonicMeasure.Heat

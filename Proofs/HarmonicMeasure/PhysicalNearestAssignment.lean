module

public import HarmonicMeasure.PhysicalCentreGeometry
public import HarmonicMeasure.ActualAssignmentProbability

@[expose] public section


/-! A genuine finite geometric assignment, constructed from actual capacity
buffers and the literal fine/coarse maximal nets. This data structure has
only geometric/partition fields, no energy, hitting or dimension conclusion.
The constructor derives every field from the actual buffers. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

structure FiniteMeshAssignment (E D : Set X) (k : NNReal) where
  card : ℕ
  centre : Fin card → X
  mesh : Fin card → NNReal
  cell : Fin card → Set X
  centre_mem : ∀ i,centre i∈E
  mesh_ne_zero : ∀ i,mesh i≠0
  mesh_le : ∀ i,mesh i ≤ k
  separated : ∀ i j,i≠j → max (mesh i : ℝ) (mesh j : ℝ) < dist (centre i) (centre j)
  measurable_cell : ∀ i,MeasurableSet (cell i)
  disjoint_cell : Pairwise (fun i j => Disjoint (cell i) (cell j))
  union_cell : (⋃ i,cell i)=D
  cell_subset_ball : ∀ i,cell i⊆Metric.closedBall (centre i) (mesh i : ℝ)

set_option backward.isDefEq.respectTransparency false in
 def physicalNearestAssignment (d : ℕ) (σ : Measure (GridSpace d))
    (E F G : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F)
    (hFE : F⊆E) (hGF : G⊆F)
    (J n M bw N : ℕ) (hnM : n ≤ M) (hbw : 0 < bw)
    (A : ℝ) (hA : 5 ≤ A) (Z U V W : Fin J → Set (GridSpace d))
    (hb : HasBandBuffers σ J G (physicalBandSmallRadius n M bw)
      (physicalBandLargeRadius n bw) A N Z U V W)
    (δ : ℝ) (k : NNReal) (hnk : dyadicRadius n ≤ (k : ℝ)) (hδ : 4*(k : ℝ) ≤ δ) :
    FiniteMeshAssignment E (bufferTrim J F U W∪coarseAvailable E F δ) k := by
  have hkpos : (0 : ℝ) < k := (dyadicRadius_pos n).trans_le hnk
  have hk : k≠0 := by exact_mod_cast hkpos.ne'
  have hδpos : 0 < δ := by linarith
  let h := physicalBandMesh (J := J) n M bw
  let Fn := bufferTrim J F U W
  letI (i : Fin J) : Fintype {x : GridSpace d // x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val} :=
    (fineSites_finite E hE.totallyBounded (extendBandSets J V) (extendBandMesh J h)
      (extendBandMesh_ne_zero J h (physicalBandMesh_ne_zero n M bw)) i.val).fintype
  letI : Fintype (CoarseSiteIndex E F δ k) := (coarseSites_finite E F hE.totallyBounded δ k hk).fintype
  let I := ApproximationIndex E F J V h δ k
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hU (i : Fin J) : MeasurableSet (U i) := (hb.2.2.2 i).1.measurableSet
  have hW (i : Fin J) : MeasurableSet (W i) := (hb.2.2.2 i).2.2.1.measurableSet
  have hFn : MeasurableSet Fn := measurableSet_bufferTrim J F hF U W hU hW
  have hFnF : Fn⊆F := fun _ hx => hx.1.1
  have hFncover : Fn⊆⋃ i,U i := fun _ hx => hx.1.2
  have hfine : ∀ i : Fin J,∀ x,x∈leastCoverClass J Fn U i →
      ∃ z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,dist x z ≤ h i := by
    intro i
    exact ((actual_physical_fine_sites d σ E F G hE hFE hGF J n M bw N A hA Z U V W hb) i).2.1
  refine ⟨Fintype.card I,
    (fun a => approximationCentre E F J V h δ k (e a)),
    (fun a => approximationMesh E F J V h δ k (e a)),
    enumeratedCell (actualAssignmentCell E F Fn J U V h δ k),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    exact approximationCentre_mem_E E F J V h δ k (e a)
  · intro a
    exact approximationMesh_ne_zero E F J V h (physicalBandMesh_ne_zero n M bw) δ k hk (e a)
  · intro a
    rcases e a with ⟨i,x⟩ | x
    · apply NNReal.coe_le_coe.mp
      exact (physicalBandMesh_upper n M bw hnM hbw i).trans hnk
    · exact le_rfl
  · intro a b hab
    exact physicalApproximationCentre_separation d σ E F G hE hFE hGF J n M bw N hnM hbw
      A hA Z U V W hb δ k hnk hδ (e a) (e b) (fun he => hab (e.injective he))
  · intro a
    exact measurableSet_actualAssignmentCell E F Fn J U V h δ k hE.isClosed.measurableSet hFn hU (e a)
  · exact enumeratedCell_disjoint _ (actualAssignmentCell_disjoint E F Fn J U V h δ k hFnF hδpos)
  · rw [iUnion_enumeratedCell,iUnion_actualAssignmentCell E F Fn J U V h δ k hE.totallyBounded hk hFncover hfine]
  · intro a
    exact actualAssignmentCell_subset_meshBall E F Fn J U V h δ k hE.totallyBounded hk hfine (e a)

end HarmonicMeasure.Approximation

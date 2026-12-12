module

public import HarmonicMeasure.NearestAssignment

@[expose] public section


/-! Reuse of the existing checked nearest-centre assignment for arbitrary
finite index types, via an explicit finite enumeration. Ties are broken by
that enumeration. Empty families are retained and require no default centre. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I]

def finiteNearestCell (A : Set X) (z : I → X) (i : I) : Set X :=
  nearestAssignmentCell A (fun j : Fin (Fintype.card I) => z ((Fintype.equivFin I).symm j))
    ((Fintype.equivFin I) i)

 theorem measurableSet_finiteNearestCell (A : Set X) (hA : MeasurableSet A)
    (z : I → X) (i : I) : MeasurableSet (finiteNearestCell A z i) :=
  measurableSet_nearestAssignmentCell A hA _ _

 theorem finiteNearestCell_disjoint (A : Set X) (z : I → X) :
    Pairwise (Disjoint on (finiteNearestCell A z)) := by
  intro i j hij
  exact nearestAssignmentCell_disjoint A _
    (fun he => hij ((Fintype.equivFin I).injective he))

 theorem iUnion_finiteNearestCell (A : Set X) (z : I → X) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : I,dist x (z i)≤M) :
    (⋃ i : I,finiteNearestCell A z i)=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hi.1
  · intro hx
    obtain ⟨i₀,hi₀⟩ := hcover x hx
    obtain ⟨j,hj⟩ := exists_nearestAssignmentCell_index A
      (fun j : Fin (Fintype.card I) => z ((Fintype.equivFin I).symm j)) x hx ((Fintype.equivFin I) i₀)
    refine mem_iUnion.mpr ⟨(Fintype.equivFin I).symm j,?_⟩
    simpa only [finiteNearestCell,Equiv.apply_symm_apply] using hj

 theorem finiteNearestCell_subset_ball (A : Set X) (z : I → X) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : I,dist x (z i)≤M) (i : I) :
    finiteNearestCell A z i⊆Metric.closedBall (z i) M := by
  have hcov : ∀ x∈A,∃ j : Fin (Fintype.card I),
      dist x (z ((Fintype.equivFin I).symm j))≤M := by
    intro x hx
    obtain ⟨j,hj⟩ := hcover x hx
    exact ⟨(Fintype.equivFin I) j,by simpa only [Equiv.symm_apply_apply] using hj⟩
  simpa only [finiteNearestCell,Equiv.symm_apply_apply] using
    nearestAssignmentCell_subset_ball A _ M hcov ((Fintype.equivFin I) i)

 theorem finiteNearestCell_nearest_and_ties (A : Set X) (z : I → X) (i : I)
    (x : X) (hx : x∈finiteNearestCell A z i) :
    x∈A ∧ (∀ j : I,dist x (z i)≤dist x (z j)) ∧
      ∀ j : I,(Fintype.equivFin I) j<(Fintype.equivFin I) i → dist x (z i)<dist x (z j) := by
  refine ⟨hx.1,?_,?_⟩
  · intro j
    simpa only [Equiv.symm_apply_apply] using hx.2.1 ((Fintype.equivFin I) j)
  · intro j hj
    simpa only [Equiv.symm_apply_apply] using hx.2.2 ((Fintype.equivFin I) j) hj

end HarmonicMeasure.Approximation

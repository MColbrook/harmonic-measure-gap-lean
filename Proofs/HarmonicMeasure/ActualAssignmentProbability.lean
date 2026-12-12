module

public import HarmonicMeasure.ActualAssignmentCells

@[expose] public section


/-! Actual normalized nearest-assignment probability under ORIGINAL mu.
The genuine finite fine/coarse site family is explicitly enumerated by
Fin(card I), the discrete index space used for the Bernoulli construction.
The individual mesh radii are retained in the actual energy-tail estimate.
Assignment weights are distinct from later equilibrium masses. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

section Enumeration
variable {I : Type*} [Fintype I]
def enumeratedCell (C : I → Set X) (j : Fin (Fintype.card I)) : Set X :=
  C ((Fintype.equivFin I).symm j)

 theorem iUnion_enumeratedCell (C : I → Set X) :
    (⋃ j : Fin (Fintype.card I),enumeratedCell C j)=⋃ i : I,C i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(Fintype.equivFin I).symm j,hj⟩
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨(Fintype.equivFin I) i,by simpa only [enumeratedCell,Equiv.symm_apply_apply] using hi⟩

 theorem enumeratedCell_disjoint (C : I → Set X) (hd : Pairwise (Disjoint on C)) :
    Pairwise (Disjoint on (enumeratedCell C)) := by
  intro i j hij
  exact hd (fun he => hij ((Fintype.equivFin I).symm.injective he))
end Enumeration

variable (μ : Measure X) [IsFiniteMeasure μ]
variable (E F Fn : Set X) (J : ℕ) (U V : Fin J → Set X) (h : Fin J → NNReal)
  (δ : ℝ) (k : NNReal)
variable [∀ i : Fin J,Fintype {x : X // x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val}]
  [Fintype (CoarseSiteIndex E F δ k)]
variable (hE : TotallyBounded E) (hk : k≠0)
  (hEm : MeasurableSet E) (hFn : MeasurableSet Fn) (hU : ∀ i,MeasurableSet (U i))
  (hFnF : Fn⊆F) (hδ : 0<δ) (hFncover : Fn⊆⋃ i,U i)
  (hfine : ∀ i : Fin J,∀ x,x∈leastCoverClass J Fn U i →
    ∃ z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,dist x z≤h i)
  (hmass : μ (Fn∪coarseAvailable E F δ)≠0)

def actualAssignmentProbability : ProbabilityMeasure (Fin (Fintype.card (ApproximationIndex E F J V h δ k))) :=
  cellProbability μ (enumeratedCell (actualAssignmentCell E F Fn J U V h δ k))
    (fun j => measurableSet_actualAssignmentCell E F Fn J U V h δ k hEm hFn hU _)
    (enumeratedCell_disjoint _ (actualAssignmentCell_disjoint E F Fn J U V h δ k hFnF hδ))
    (by rw [iUnion_enumeratedCell,iUnion_actualAssignmentCell E F Fn J U V h δ k hE hk hFncover hfine];exact hmass)

 theorem actualAssignmentProbability_singleton
    (a : Fin (Fintype.card (ApproximationIndex E F J V h δ k))) :
    (actualAssignmentProbability μ E F Fn J U V h δ k hE hk hEm hFn hU hFnF hδ hFncover hfine hmass :
      Measure (Fin (Fintype.card (ApproximationIndex E F J V h δ k)))) {a}=
        μ (enumeratedCell (actualAssignmentCell E F Fn J U V h δ k) a)/μ (Fn∪coarseAvailable E F δ) := by
  have hmC : μ (⋃ j : Fin (Fintype.card (ApproximationIndex E F J V h δ k)),
      enumeratedCell (actualAssignmentCell E F Fn J U V h δ k) j)≠0 := by
    rw [iUnion_enumeratedCell,iUnion_actualAssignmentCell E F Fn J U V h δ k hE hk hFncover hfine]
    exact hmass
  have hs := cellProbability_singleton μ (enumeratedCell (actualAssignmentCell E F Fn J U V h δ k))
    (fun j => measurableSet_actualAssignmentCell E F Fn J U V h δ k hEm hFn hU _)
    (enumeratedCell_disjoint _ (actualAssignmentCell_disjoint E F Fn J U V h δ k hFnF hδ)) hmC a
  simpa only [actualAssignmentProbability,iUnion_enumeratedCell,
    iUnion_actualAssignmentCell E F Fn J U V h δ k hE hk hFncover hfine] using hs

include hE hk hFncover hfine in
 theorem actualAssignmentWeight_eq
    (a : Fin (Fintype.card (ApproximationIndex E F J V h δ k))) :
    cellWeight μ (enumeratedCell (actualAssignmentCell E F Fn J U V h δ k)) a=
      (μ (enumeratedCell (actualAssignmentCell E F Fn J U V h δ k) a)/μ (Fn∪coarseAvailable E F δ)).toReal := by
  unfold cellWeight
  rw [iUnion_enumeratedCell,iUnion_actualAssignmentCell E F Fn J U V h δ k hE hk hFncover hfine]

 theorem actualAssignmentProbability_energy_tail (q : ℕ)
    (hmesh : ∀ a : ApproximationIndex E F J V h δ k,approximationMesh E F J V h δ k a≤k) :
    (∑ a : Fin (Fintype.card (ApproximationIndex E F J V h δ k)),
      ((actualAssignmentProbability μ E F Fn J U V h δ k hE hk hEm hFn hU hFnF hδ hFncover hfine hmass :
        Measure (Fin (Fintype.card (ApproximationIndex E F J V h δ k)))) {a})^2*
        ((ENNReal.ofReal (approximationMesh E F J V h δ k
          ((Fintype.equivFin (ApproximationIndex E F J V h δ k)).symm a) : ℝ))^q)⁻¹)≤
      ((2 : ENNReal)^q/(μ (Fn∪coarseAvailable E F δ))^2)*localRieszEnergy q μ (k : ℝ) := by
  have hmC : μ (⋃ a : Fin (Fintype.card (ApproximationIndex E F J V h δ k)),
      enumeratedCell (actualAssignmentCell E F Fn J U V h δ k) a)≠0 := by
    rw [iUnion_enumeratedCell,iUnion_actualAssignmentCell E F Fn J U V h δ k hE hk hFncover hfine]
    exact hmass
  have hp := cellProbability_energy_bound q μ (enumeratedCell (actualAssignmentCell E F Fn J U V h δ k))
    (fun j => measurableSet_actualAssignmentCell E F Fn J U V h δ k hEm hFn hU _)
    (enumeratedCell_disjoint _ (actualAssignmentCell_disjoint E F Fn J U V h δ k hFnF hδ)) hmC
    (fun a => approximationCentre E F J V h δ k ((Fintype.equivFin _).symm a))
    (fun a => (approximationMesh E F J V h δ k ((Fintype.equivFin _).symm a) : ℝ))
    (k : ℝ) (fun a => by exact_mod_cast hmesh ((Fintype.equivFin _).symm a))
    (fun a => actualAssignmentCell_subset_meshBall E F Fn J U V h δ k hE hk hfine _)
  simpa only [actualAssignmentProbability,iUnion_enumeratedCell,
    iUnion_actualAssignmentCell E F Fn J U V h δ k hE hk hFncover hfine] using hp

end HarmonicMeasure.Approximation

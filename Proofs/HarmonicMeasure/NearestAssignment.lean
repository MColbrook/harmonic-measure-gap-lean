module

public import HarmonicMeasure.CellMassProbability

@[expose] public section


/-! Literal nearest-centre assignment with ties broken by the finite index.
The cells are genuinely Borel, disjoint, cover every point with an available
centre, and stay inside the uniform covering mesh ball. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Potential
variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] {N : ℕ}

def nearestAssignmentCell (A : Set α) (z : Fin N → α) (i : Fin N) : Set α :=
  A∩{x | (∀ j : Fin N,dist x (z i)≤dist x (z j)) ∧
    (∀ j : Fin N,j < i → dist x (z i)<dist x (z j))}

theorem measurableSet_nearestAssignmentCell (A : Set α) (hA : MeasurableSet A)
    (z : Fin N → α) (i : Fin N) : MeasurableSet (nearestAssignmentCell A z i) := by
  have hm (j : Fin N) : Measurable (fun x : α => dist x (z j)) := by fun_prop
  have hnear : MeasurableSet {x : α | ∀ j : Fin N,dist x (z i)≤dist x (z j)} := by
    simpa only [setOf_forall] using MeasurableSet.iInter (fun j => measurableSet_le (hm i) (hm j))
  have htie : MeasurableSet {x : α | ∀ j : Fin N,j < i → dist x (z i)<dist x (z j)} := by
    simpa only [setOf_forall] using MeasurableSet.iInter (fun j =>
      MeasurableSet.iInter (fun _h : j < i => measurableSet_lt (hm i) (hm j)))
  exact hA.inter (hnear.inter htie)

theorem nearestAssignmentCell_disjoint (A : Set α) (z : Fin N → α) :
    Pairwise (Disjoint on (nearestAssignmentCell A z)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hi.2.1 j)) (hj.2.2 i h)
  · exact (not_lt_of_ge (hj.2.1 i)) (hi.2.2 j h)

theorem exists_nearestAssignmentCell_index (A : Set α) (z : Fin N → α)
    (x : α) (hxA : x∈A) (i₀ : Fin N) : ∃ i : Fin N,x∈nearestAssignmentCell A z i := by
  classical
  let J := Finset.univ.image (fun i : Fin N => dist x (z i))
  have hJ : J.Nonempty := ⟨dist x (z i₀),Finset.mem_image.mpr ⟨i₀,Finset.mem_univ _,rfl⟩⟩
  let d := J.min' hJ
  obtain ⟨i₁,hi₁,hd₁⟩ := Finset.mem_image.mp (Finset.min'_mem J hJ)
  let K := Finset.univ.filter (fun i : Fin N => dist x (z i)=d)
  have hK : K.Nonempty := ⟨i₁,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd₁⟩⟩
  let i := K.min' hK
  have hdi : dist x (z i)=d := (Finset.mem_filter.mp (Finset.min'_mem K hK)).2
  have hnear (j : Fin N) : dist x (z i)≤dist x (z j) := by
    rw [hdi]
    exact Finset.min'_le J _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  refine ⟨i,hxA,hnear,?_⟩
  intro j hji
  by_contra hn
  have heq : dist x (z j)=dist x (z i) := le_antisymm (le_of_not_gt hn) (hnear j)
  have hjK : j∈K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq.trans hdi⟩
  exact not_lt_of_ge (Finset.min'_le K j hjK) hji

theorem iUnion_nearestAssignmentCell (A : Set α) (z : Fin N → α) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : Fin N,dist x (z i)≤M) :
    (⋃ i : Fin N,nearestAssignmentCell A z i)=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hi.1
  · intro hx
    obtain ⟨i₀,_⟩ := hcover x hx
    exact mem_iUnion.mpr (exists_nearestAssignmentCell_index A z x hx i₀)

theorem nearestAssignmentCell_subset_ball (A : Set α) (z : Fin N → α) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : Fin N,dist x (z i)≤M) (i : Fin N) :
    nearestAssignmentCell A z i⊆Metric.closedBall (z i) M := by
  intro x hx
  obtain ⟨j,hj⟩ := hcover x hx.1
  exact (hx.2.1 j).trans hj

def nearestAssignmentProbability (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (hA : MeasurableSet A) (z : Fin N → α) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : Fin N,dist x (z i)≤M) (hmass : μ A≠0) : ProbabilityMeasure (Fin N) :=
  cellProbability μ (nearestAssignmentCell A z) (measurableSet_nearestAssignmentCell A hA z)
    (nearestAssignmentCell_disjoint A z) (by rw [iUnion_nearestAssignmentCell A z M hcover];exact hmass)

theorem nearestAssignmentWeight_eq (μ : Measure α) (A : Set α) (z : Fin N → α) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : Fin N,dist x (z i)≤M) (i : Fin N) :
    cellWeight μ (nearestAssignmentCell A z) i=(μ (nearestAssignmentCell A z i)/μ A).toReal := by
  unfold cellWeight
  rw [iUnion_nearestAssignmentCell A z M hcover]

theorem nearestAssignment_probability_energy_bound (q : ℕ) (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (hA : MeasurableSet A) (z : Fin N → α) (M : ℝ)
    (hcover : ∀ x∈A,∃ i : Fin N,dist x (z i)≤M) (hmass : μ A≠0) :
    (∑ i : Fin N,((nearestAssignmentProbability μ A hA z M hcover hmass : Measure (Fin N)) {i})^2*
      ((ENNReal.ofReal M)^q)⁻¹)≤((2 : ℝ≥0∞)^q/(μ A)^2)*localRieszEnergy q μ M := by
  have hmassC : μ (⋃ i : Fin N,nearestAssignmentCell A z i)≠0 := by
    rw [iUnion_nearestAssignmentCell A z M hcover]
    exact hmass
  have h := cellProbability_energy_bound q μ (nearestAssignmentCell A z)
    (measurableSet_nearestAssignmentCell A hA z) (nearestAssignmentCell_disjoint A z) hmassC
    z (fun _ => M) M (fun _ => le_rfl) (nearestAssignmentCell_subset_ball A z M hcover)
  simpa only [nearestAssignmentProbability,iUnion_nearestAssignmentCell A z M hcover] using h

end HarmonicMeasure.Potential

module

public import HarmonicMeasure.EnergyAssignment
public import HarmonicMeasure.BernoulliWeights

@[expose] public section


/-! Actual measurable assignment to finitely many mesh balls, with deterministic
index tie-breaking, actual assigned-set mass and derived probability weights.
A point is assigned to its first eligible mesh ball; all estimates require
only its proved distance <= that ball's mesh, as in the paper. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Potential
open HarmonicMeasure.Symbolic
variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] {N : ℕ}

def ballAssignmentCell (A : Set α) (z : Fin N → α) (m : Fin N → ℝ) (i : Fin N) : Set α :=
  (A∩Metric.closedBall (z i) (m i)) \ ⋃ j : Fin N,⋃ (_ : j < i),Metric.closedBall (z j) (m j)

def ballAssignedSet (A : Set α) (z : Fin N → α) (m : Fin N → ℝ) : Set α :=
  A∩⋃ i : Fin N,Metric.closedBall (z i) (m i)

theorem measurableSet_ballAssignmentCell (A : Set α) (hA : MeasurableSet A)
    (z : Fin N → α) (m : Fin N → ℝ) (i : Fin N) :
    MeasurableSet (ballAssignmentCell A z m i) :=
  (hA.inter Metric.isClosed_closedBall.measurableSet).diff
    (MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => Metric.isClosed_closedBall.measurableSet)))

theorem ballAssignmentCell_subset_ball (A : Set α) (z : Fin N → α) (m : Fin N → ℝ) (i : Fin N) :
    ballAssignmentCell A z m i⊆Metric.closedBall (z i) (m i) := fun _ h => h.1.2

theorem ballAssignmentCell_subset_assigned (A : Set α) (z : Fin N → α) (m : Fin N → ℝ) (i : Fin N) :
    ballAssignmentCell A z m i⊆ballAssignedSet A z m :=
  fun _ h => ⟨h.1.1,mem_iUnion.mpr ⟨i,h.1.2⟩⟩

theorem ballAssignmentCell_disjoint (A : Set α) (z : Fin N → α) (m : Fin N → ℝ) :
    Pairwise (Disjoint on (ballAssignmentCell A z m)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,hi.1.2⟩⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hj.1.2⟩⟩)

theorem iUnion_ballAssignmentCell (A : Set α) (z : Fin N → α) (m : Fin N → ℝ) :
    (⋃ i : Fin N,ballAssignmentCell A z m i)=ballAssignedSet A z m := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ballAssignmentCell_subset_assigned A z m i hi
  · rintro ⟨hxA,hxB⟩
    let J := Finset.univ.filter (fun i : Fin N => x∈Metric.closedBall (z i) (m i))
    have hJ : J.Nonempty := by
      obtain ⟨i,hi⟩ := mem_iUnion.mp hxB
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    let i := J.min' hJ
    have hi : x∈Metric.closedBall (z i) (m i) := (Finset.mem_filter.mp (Finset.min'_mem J hJ)).2
    apply mem_iUnion.mpr
    refine ⟨i,⟨hxA,hi⟩,?_⟩
    intro hearlier
    obtain ⟨j,hj⟩ := mem_iUnion.mp hearlier
    obtain ⟨hji,hjB⟩ := mem_iUnion.mp hj
    have hjJ : j∈J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hjB⟩
    exact not_lt_of_ge (Finset.min'_le J j hjJ) hji

theorem ballAssignment_sum_mass (μ : Measure α) (A : Set α) (hA : MeasurableSet A)
    (z : Fin N → α) (m : Fin N → ℝ) :
    (∑ i : Fin N,μ (ballAssignmentCell A z m i))=μ (ballAssignedSet A z m) := by
  rw [←iUnion_ballAssignmentCell,measure_iUnion (ballAssignmentCell_disjoint A z m)
    (measurableSet_ballAssignmentCell A hA z m),tsum_fintype]

def ballAssignmentWeight (μ : Measure α) (A : Set α) (z : Fin N → α) (m : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (μ (ballAssignmentCell A z m i)/μ (ballAssignedSet A z m)).toReal

theorem ballAssignmentWeight_nonneg (μ : Measure α) (A : Set α)
    (z : Fin N → α) (m : Fin N → ℝ) (i : Fin N) : 0≤ballAssignmentWeight μ A z m i :=
  ENNReal.toReal_nonneg

theorem ballAssignmentWeight_coe (μ : Measure α) [IsFiniteMeasure μ] (A : Set α)
    (z : Fin N → α) (m : Fin N → ℝ) (hmass : μ (ballAssignedSet A z m)≠0) (i : Fin N) :
    ENNReal.ofReal (ballAssignmentWeight μ A z m i)=
      μ (ballAssignmentCell A z m i)/μ (ballAssignedSet A z m) := by
  exact ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top μ _)
    (ENNReal.inv_ne_top.mpr hmass))

theorem ballAssignmentWeight_sum_one (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (hA : MeasurableSet A) (z : Fin N → α) (m : Fin N → ℝ)
    (hmass : μ (ballAssignedSet A z m)≠0) : (∑ i : Fin N,ballAssignmentWeight μ A z m i)=1 := by
  have hn : (∑ i : Fin N,μ (ballAssignmentCell A z m i)/μ (ballAssignedSet A z m))=1 := by
    rw [←ENNReal.sum_div,ballAssignment_sum_mass μ A hA z m,
      ENNReal.div_self hmass (measure_ne_top μ _)]
  calc
    _ = (∑ i : Fin N,μ (ballAssignmentCell A z m i)/μ (ballAssignedSet A z m)).toReal := by
      exact (ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (measure_ne_top μ _)
        (ENNReal.inv_ne_top.mpr hmass))).symm
    _ = 1 := by rw [hn];rfl

def ballAssignmentProbability (μ : Measure α) [IsFiniteMeasure μ] (A : Set α)
    (hA : MeasurableSet A) (z : Fin N → α) (m : Fin N → ℝ)
    (hmass : μ (ballAssignedSet A z m)≠0) : ProbabilityMeasure (Fin N) :=
  finiteWeightProbability (ballAssignmentWeight μ A z m) (ballAssignmentWeight_nonneg μ A z m)
    (ballAssignmentWeight_sum_one μ A hA z m hmass)

theorem ballAssignmentWeight_energy_bound (q : ℕ) (μ : Measure α) [IsFiniteMeasure μ]
    (A : Set α) (hA : MeasurableSet A) (z : Fin N → α) (m : Fin N → ℝ) (k : ℝ)
    (hm : ∀ i,m i≤k) (hmass : μ (ballAssignedSet A z m)≠0) :
    (∑ i : Fin N,(ENNReal.ofReal (ballAssignmentWeight μ A z m i))^2*
      ((ENNReal.ofReal (m i))^q)⁻¹)≤
      ((2 : ℝ≥0∞)^q/(μ (ballAssignedSet A z m))^2)*localRieszEnergy q μ k := by
  simp_rw [ballAssignmentWeight_coe μ A z m hmass]
  exact normalized_assignment_energy_tail_bound q μ (ballAssignmentCell A z m)
    (measurableSet_ballAssignmentCell A hA z m) (ballAssignmentCell_disjoint A z m) z m k hm
    (ballAssignmentCell_subset_ball A z m) (μ (ballAssignedSet A z m))

end HarmonicMeasure.Potential

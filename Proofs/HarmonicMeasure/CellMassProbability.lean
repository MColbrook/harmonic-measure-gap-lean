module

public import HarmonicMeasure.EnergyAssignment
public import HarmonicMeasure.BernoulliWeights

@[expose] public section


/-! The actual probability of normalized masses of any finite measurable
disjoint assignment cells. This applies to the manuscript's nearest-centre
cells as well as other proved geometric assignments; zero weights are retained. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Potential
open HarmonicMeasure.Symbolic
variable {α I : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def cellWeight (μ : Measure α) (C : I → Set α) (i : I) : ℝ :=
  (μ (C i)/μ (⋃ j : I,C j)).toReal

theorem disjoint_cell_sum_mass (μ : Measure α) (C : I → Set α)
    (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C)) :
    (∑ i,μ (C i))=μ (⋃ i : I,C i) := by
  rw [measure_iUnion hd hC,tsum_fintype]

theorem cellWeight_nonneg (μ : Measure α) (C : I → Set α) (i : I) : 0≤cellWeight μ C i :=
  ENNReal.toReal_nonneg

theorem cellWeight_coe (μ : Measure α) [IsFiniteMeasure μ] (C : I → Set α)
    (hmass : μ (⋃ j : I,C j)≠0) (i : I) :
    ENNReal.ofReal (cellWeight μ C i)=μ (C i)/μ (⋃ j : I,C j) :=
  ENNReal.ofReal_toReal (ENNReal.mul_ne_top (measure_ne_top μ _) (ENNReal.inv_ne_top.mpr hmass))

theorem cellWeight_sum_one (μ : Measure α) [IsFiniteMeasure μ] (C : I → Set α)
    (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hmass : μ (⋃ j : I,C j)≠0) : (∑ i,cellWeight μ C i)=1 := by
  have hn : (∑ i,μ (C i)/μ (⋃ j : I,C j))=1 := by
    rw [←ENNReal.sum_div,disjoint_cell_sum_mass μ C hC hd,
      ENNReal.div_self hmass (measure_ne_top μ _)]
  calc
    _ = (∑ i,μ (C i)/μ (⋃ j : I,C j)).toReal :=
      (ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top (measure_ne_top μ _)
        (ENNReal.inv_ne_top.mpr hmass))).symm
    _ = 1 := by rw [hn];rfl

def cellProbability (μ : Measure α) [IsFiniteMeasure μ] (C : I → Set α)
    (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hmass : μ (⋃ j : I,C j)≠0) : ProbabilityMeasure I :=
  finiteWeightProbability (cellWeight μ C) (cellWeight_nonneg μ C)
    (cellWeight_sum_one μ C hC hd hmass)

theorem cellProbability_singleton (μ : Measure α) [IsFiniteMeasure μ] (C : I → Set α)
    (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hmass : μ (⋃ j : I,C j)≠0) (i : I) :
    (cellProbability μ C hC hd hmass : Measure I) {i}=μ (C i)/μ (⋃ j : I,C j) := by
  rw [show (cellProbability μ C hC hd hmass : Measure I)=finiteWeightMeasure (cellWeight μ C) from rfl,
    finiteWeightMeasure_singleton,cellWeight_coe μ C hmass]

theorem cellProbability_energy_bound (q : ℕ) (μ : Measure α) [IsFiniteMeasure μ]
    (C : I → Set α) (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hmass : μ (⋃ j : I,C j)≠0) (z : I → α) (m : I → ℝ) (k : ℝ)
    (hm : ∀ i,m i≤k) (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i)) :
    (∑ i,((cellProbability μ C hC hd hmass : Measure I) {i})^2*((ENNReal.ofReal (m i))^q)⁻¹)≤
      ((2 : ℝ≥0∞)^q/(μ (⋃ j : I,C j))^2)*localRieszEnergy q μ k := by
  simp_rw [cellProbability_singleton]
  exact normalized_assignment_energy_tail_bound q μ C hC hd z m k hm hball _

end HarmonicMeasure.Potential

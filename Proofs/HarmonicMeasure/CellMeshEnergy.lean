module

public import HarmonicMeasure.CellMassProbability
public import HarmonicMeasure.EnergyMeshRatio

@[expose] public section


/-! The actual energy ratio for arbitrary genuine measurable assignment cells,
including the manuscript's literal nearest-centre assignment. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

theorem cellEnergyRatio_bound (q : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hmass : μ (⋃ i : I,C i)≠0) (z : I → X) (m : I → NNReal)
    (hm : ∀ i,m i≠0) (k : ℝ) (hmax : ∀ i,(m i : ℝ)≤k)
    (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i : ℝ))
    (L : NNReal) (hL : L≠0) (hscale : ∀ i,Dilation.ratio (S.maps i)=m i/L) :
    S.bernoulliEnergyRatio q (cellProbability μ C hC hd hmass : Measure I)≤
      (((2 : ℝ≥0∞)^q*(L : ℝ≥0∞)^q)/(μ (⋃ i : I,C i))^2)*localRieszEnergy q μ k := by
  have hE := cellProbability_energy_bound q μ C hC hd hmass z (fun i => (m i : ℝ)) k hmax hball
  simp only [ENNReal.ofReal_coe_nnreal] at hE
  calc
    _ = (L : ℝ≥0∞)^q*(∑ i,((cellProbability μ C hC hd hmass : Measure I) {i})^2*
        ((m i : ℝ≥0∞)^q)⁻¹) :=
      S.bernoulliEnergyRatio_mesh q _ m hm L hL hscale
    _ ≤ (L : ℝ≥0∞)^q*(((2 : ℝ≥0∞)^q/(μ (⋃ i : I,C i))^2)*localRieszEnergy q μ k) :=
      mul_le_mul' le_rfl hE
    _ = _ := by simp only [div_eq_mul_inv];ac_rfl

theorem cellEnergyRatio_half_mass_bound (q : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (C : I → Set X) (hC : ∀ i,MeasurableSet (C i)) (hd : Pairwise (Disjoint on C))
    (hmass : μ (⋃ i : I,C i)≠0) (hhalf : (1/2 : ℝ≥0∞)≤μ (⋃ i : I,C i))
    (z : I → X) (m : I → NNReal) (hm : ∀ i,m i≠0) (k : ℝ) (hmax : ∀ i,(m i : ℝ)≤k)
    (hball : ∀ i,C i⊆Metric.closedBall (z i) (m i : ℝ))
    (L : NNReal) (hL : L≠0) (hscale : ∀ i,Dilation.ratio (S.maps i)=m i/L) :
    S.bernoulliEnergyRatio q (cellProbability μ C hC hd hmass : Measure I)≤
      (4*(2 : ℝ≥0∞)^q*(L : ℝ≥0∞)^q)*localRieszEnergy q μ k := by
  have hi : ((μ (⋃ i : I,C i))^2)⁻¹≤(4 : ℝ≥0∞) := by
    calc
      _ ≤ (((1/2 : ℝ≥0∞)^2)⁻¹) := ENNReal.inv_le_inv.mpr (pow_le_pow_left' hhalf 2)
      _ = 4 := by rw [one_div,ENNReal.inv_pow,inv_inv];norm_num
  calc
    _ ≤ (((2 : ℝ≥0∞)^q*(L : ℝ≥0∞)^q)/(μ (⋃ i : I,C i))^2)*localRieszEnergy q μ k :=
      S.cellEnergyRatio_bound q μ C hC hd hmass z m hm k hmax hball L hL hscale
    _ ≤ (((2 : ℝ≥0∞)^q*(L : ℝ≥0∞)^q)*4)*localRieszEnergy q μ k := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl hi) le_rfl
    _ = _ := by ac_rfl

end HarmonicMeasure.SelfSimilar.SimilaritySystem

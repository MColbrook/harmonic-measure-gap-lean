module

public import HarmonicMeasure.BernoulliEnergyKernel
public import HarmonicMeasure.BernoulliEnergyCoefficients

@[expose] public section


/-! Each actual first-difference layer contributes Gamma^n times the actual
first-digit cross energy. The full actual Riesz product energy is their sum. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

def bernoulliCrossEnergy (q : ℕ) (p : Measure I) [IsProbabilityMeasure p] : ℝ≥0∞ :=
  ∫⁻ z,S.codingRieszKernel q z ∂((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross

theorem lintegral_codingKernel_prefix_cross (q : ℕ) (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    (∫⁻ z,S.codingRieszKernel q z ∂
      (((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross).map (pairPrefixMap w))=
      ((S.wordRatio (wordOfBlock w) : ℝ≥0∞)^q)⁻¹*S.bernoulliCrossEnergy q p := by
  calc
    _ = ∫⁻ z,S.codingRieszKernel q (pairPrefixMap w z) ∂
        ((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross :=
      lintegral_map (S.measurable_codingRieszKernel q) (measurable_pairPrefixMap w)
    _ = ∫⁻ z,((S.wordRatio (wordOfBlock w) : ℝ≥0∞)^q)⁻¹*S.codingRieszKernel q z ∂
        ((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross :=
      lintegral_congr (fun z => S.codingRieszKernel_prefix q w z)
    _ = _ := lintegral_const_mul _ (S.measurable_codingRieszKernel q)

theorem bernoulli_layer_energy (q : ℕ) (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    (∫⁻ z,S.codingRieszKernel q z ∂
      ((bernoulliSequence p).prod (bernoulliSequence p)).restrict (pairFirstDifference n))=
      (S.bernoulliEnergyRatio q p)^n*S.bernoulliCrossEnergy q p := by
  calc
    _ = ∑ w : Fin n → I,(bernoulliSequence p (futureCylinder w))^2*
        (((S.wordRatio (wordOfBlock w) : ℝ≥0∞)^q)⁻¹*S.bernoulliCrossEnergy q p) := by
      rw [bernoulli_layer_measure_decomposition,lintegral_sum_measure,tsum_fintype]
      apply Finset.sum_congr rfl
      intro w _
      rw [lintegral_smul_measure,S.lintegral_codingKernel_prefix_cross]
      rfl
    _ = (∑ w : Fin n → I,(bernoulliSequence p (futureCylinder w))^2*
        ((S.wordRatio (wordOfBlock w) : ℝ≥0∞)^q)⁻¹)*S.bernoulliCrossEnergy q p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      exact (mul_assoc _ _ _).symm
    _ = _ := by rw [S.sum_bernoulli_block_energy_coefficient]

theorem bernoulli_rieszEnergy_series (q : ℕ) (p : Measure I) [IsProbabilityMeasure p]
    (hsmall : (∑ i : I,p {i}^2)<1) :
    rieszEnergy q (S.codedMeasure (bernoulliSequence p))=
      ∑' n : ℕ,(S.bernoulliEnergyRatio q p)^n*S.bernoulliCrossEnergy q p := by
  rw [S.rieszEnergy_codedMeasure,
    lintegral_pair_firstDifference_decomposition _ (bernoulli_pair_diagonal_null p hsmall)
      _ (S.measurable_codingRieszKernel q)]
  exact tsum_congr (fun n => S.bernoulli_layer_energy q p n)

end HarmonicMeasure.SelfSimilar.SimilaritySystem

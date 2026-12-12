module

public import HarmonicMeasure.BernoulliEnergyLayers
public import RieszTransport

@[expose] public section


/-! Finite actual Bernoulli Riesz energy under precisely Gamma<1. Separation
proves the actual cross energy finite, and the actual first-difference series
sums to C/(1-Gamma). No finite energy or energy recurrence is an assumption. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

theorem bernoulliCrossEnergy_ne_top (q : ℕ) (p : Measure I) [IsProbabilityMeasure p] :
    S.bernoulliCrossEnergy q p≠∞ := by
  obtain ⟨δ,hδ,hsep⟩ := S.exists_coding_prefix_bounds
  let B : ℝ≥0∞ := ((ENNReal.ofReal δ)^q)⁻¹
  have hB : B≠∞ := ENNReal.inv_ne_top.mpr (pow_ne_zero q (ENNReal.ofReal_pos.mpr hδ).ne')
  have hkernel (z : (ℕ → I)×(ℕ → I)) (hz : z∈pairCross) : S.codingRieszKernel q z≤B := by
    have hd : δ≤dist (S.coding z.1) (S.coding z.2) := by
      simpa [wordRatio] using (hsep z.1 z.2 0 (by simp) hz).1
    have he : ENNReal.ofReal δ≤edist (S.coding z.1) (S.coding z.2) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hd
    exact ENNReal.inv_le_inv.mpr (pow_le_pow_left' he q)
  have hm : ((bernoulliSequence p).prod (bernoulliSequence p)) pairCross≤1 := by
    simpa only [measure_univ] using
      (measure_mono (subset_univ (pairCross (I := I))) :
        ((bernoulliSequence p).prod (bernoulliSequence p)) pairCross≤
          ((bernoulliSequence p).prod (bernoulliSequence p)) univ)
  have hC : S.bernoulliCrossEnergy q p≤B := by
    calc
      _ ≤ ∫⁻ _z : (ℕ → I)×(ℕ → I),B ∂
          ((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_pairCross] with z hz
        exact hkernel z hz
      _ = B*((bernoulliSequence p).prod (bernoulliSequence p)) pairCross := by simp
      _ ≤ B*1 := mul_le_mul' le_rfl hm
      _ = B := mul_one _
  exact ne_top_of_le_ne_top hB hC

theorem bernoulli_rieszEnergy_formula (q : ℕ) (p : Measure I) [IsProbabilityMeasure p]
    (hΓ : S.bernoulliEnergyRatio q p<1) :
    rieszEnergy q (S.codedMeasure (bernoulliSequence p))=
      S.bernoulliCrossEnergy q p/(1-S.bernoulliEnergyRatio q p) := by
  rw [S.bernoulli_rieszEnergy_series q p ((S.sum_squared_mass_le_bernoulliEnergyRatio q p).trans_lt hΓ),
    ENNReal.tsum_mul_right,ENNReal.tsum_geometric,div_eq_mul_inv,mul_comm]

theorem bernoulli_rieszEnergy_ne_top (q : ℕ) (p : Measure I) [IsProbabilityMeasure p]
    (hΓ : S.bernoulliEnergyRatio q p<1) :
    rieszEnergy q (S.codedMeasure (bernoulliSequence p))≠∞ := by
  rw [S.bernoulli_rieszEnergy_formula q p hΓ,div_eq_mul_inv]
  exact ENNReal.mul_ne_top (S.bernoulliCrossEnergy_ne_top q p)
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hΓ).ne')

end HarmonicMeasure.SelfSimilar.SimilaritySystem

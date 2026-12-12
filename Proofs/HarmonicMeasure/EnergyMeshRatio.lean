module

public import HarmonicMeasure.EnergyAssignmentWeights
public import HarmonicMeasure.BernoulliEnergyCoefficients

@[expose] public section


/-! The manuscript mesh-to-contraction coefficient is derived for actual
assigned probability weights and actual Dilation ratios r_i=m_i/L. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

theorem inverse_pow_div_nnreal (m L : NNReal) (hm : m≠0) (hL : L≠0) (q : ℕ) :
    (((m/L : NNReal) : ℝ≥0∞)^q)⁻¹=(L : ℝ≥0∞)^q*((m : ℝ≥0∞)^q)⁻¹ := by
  calc
    _ = ((((m/L)^q)⁻¹ : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (pow_ne_zero q (div_ne_zero hm hL)),ENNReal.coe_pow]
    _ = ((L^q*(m^q)⁻¹ : NNReal) : ℝ≥0∞) := by
      congr 1
      rw [div_pow,inv_div,div_eq_mul_inv]
    _ = _ := by
      rw [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_inv (pow_ne_zero q hm),ENNReal.coe_pow]

end HarmonicMeasure.Potential
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem I X)

theorem bernoulliEnergyRatio_mesh (q : ℕ) (p : Measure I) (m : I → NNReal)
    (hm : ∀ i,m i≠0) (L : NNReal) (hL : L≠0)
    (hscale : ∀ i,Dilation.ratio (S.maps i)=m i/L) :
    S.bernoulliEnergyRatio q p=(L : ℝ≥0∞)^q*
      (∑ i,p {i}^2*((m i : ℝ≥0∞)^q)⁻¹) := by
  unfold bernoulliEnergyRatio
  simp_rw [hscale,inverse_pow_div_nnreal _ _ (hm _) hL]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

end HarmonicMeasure.SelfSimilar.SimilaritySystem

namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {N : ℕ} {X : Type*} [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (S : SimilaritySystem (Fin N) X)

theorem ballAssignmentEnergyRatio_bound (q : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (z : Fin N → X) (m : Fin N → NNReal)
    (hm : ∀ i,m i≠0) (k : ℝ) (hmax : ∀ i,(m i : ℝ)≤k)
    (hmass : μ (ballAssignedSet A z (fun i => (m i : ℝ)))≠0)
    (L : NNReal) (hL : L≠0) (hscale : ∀ i,Dilation.ratio (S.maps i)=m i/L) :
    S.bernoulliEnergyRatio q
        (ballAssignmentProbability μ A hA z (fun i => (m i : ℝ)) hmass : Measure (Fin N))≤
      (((2 : ℝ≥0∞)^q*(L : ℝ≥0∞)^q)/(μ (ballAssignedSet A z (fun i => (m i : ℝ))))^2)*
        localRieszEnergy q μ k := by
  let p := ballAssignmentProbability μ A hA z (fun i => (m i : ℝ)) hmass
  have hp (i : Fin N) : (p : Measure (Fin N)) {i}=
      ENNReal.ofReal (ballAssignmentWeight μ A z (fun i => (m i : ℝ)) i) :=
    finiteWeightMeasure_singleton _ i
  have hE := ballAssignmentWeight_energy_bound q μ A hA z (fun i => (m i : ℝ)) k hmax hmass
  simp only [ENNReal.ofReal_coe_nnreal] at hE
  calc
    _ = (L : ℝ≥0∞)^q*(∑ i : Fin N,(ENNReal.ofReal
        (ballAssignmentWeight μ A z (fun j => (m j : ℝ)) i))^2*
          ((m i : ℝ≥0∞)^q)⁻¹) := by
      rw [S.bernoulliEnergyRatio_mesh q (p : Measure (Fin N)) m hm L hL hscale]
      simp_rw [hp]
    _ ≤ (L : ℝ≥0∞)^q*
        (((2 : ℝ≥0∞)^q/(μ (ballAssignedSet A z (fun i => (m i : ℝ))))^2)*localRieszEnergy q μ k) :=
      mul_le_mul' le_rfl hE
    _ = _ := by simp only [div_eq_mul_inv];ac_rfl

end HarmonicMeasure.SelfSimilar.SimilaritySystem

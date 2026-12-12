module

public import HarmonicMeasure.BernoulliWordGeometry
public import HarmonicMeasure.BernoulliRieszScaling
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! The literal variable-ratio coefficient Gamma=sum p_i^2 r_i^(-q).
Finite-word coefficients sum to Gamma^n; no max-weight bound replaces Gamma. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Symbolic

theorem inverse_pow_prod_nnreal {J : Type*} [Fintype J] (r : J → NNReal)
    (hr : ∀ j,r j≠0) (q : ℕ) :
    (((∏ j,r j : NNReal) : ℝ≥0∞)^q)⁻¹=∏ j,((r j : ℝ≥0∞)^q)⁻¹ := by
  have hp : (∏ j,r j)^q≠0 := pow_ne_zero q (Finset.prod_ne_zero_iff.mpr (fun j _ => hr j))
  calc
    _ = ((((∏ j,r j)^q)⁻¹ : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv hp,ENNReal.coe_pow]
    _ = ((∏ j,(r j^q)⁻¹ : NNReal) : ℝ≥0∞) := by
      congr 1
      rw [←Finset.prod_pow,Finset.prod_inv_distrib]
    _ = ∏ j,(((r j^q)⁻¹ : NNReal) : ℝ≥0∞) := ENNReal.ofNNReal_finsetProd Finset.univ (fun j => (r j^q)⁻¹)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro j _
      rw [ENNReal.coe_inv (pow_ne_zero q (hr j)),ENNReal.coe_pow]

end HarmonicMeasure.Symbolic
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

def bernoulliEnergyRatio (q : ℕ) (p : Measure I) : ℝ≥0∞ :=
  ∑ i,p {i}^2*((Dilation.ratio (S.maps i) : ℝ≥0∞)^q)⁻¹

theorem bernoulli_block_energy_coefficient (q : ℕ) (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    (bernoulliSequence p (futureCylinder w))^2*
        ((S.wordRatio (wordOfBlock w) : ℝ≥0∞)^q)⁻¹=
      ∏ j,p {w j}^2*((Dilation.ratio (S.maps (w j)) : ℝ≥0∞)^q)⁻¹ := by
  rw [bernoulli_futureCylinder,S.wordRatio_wordOfBlock,←Finset.prod_pow,
    inverse_pow_prod_nnreal _ (fun j => Dilation.ratio_ne_zero (S.maps (w j))),
    Finset.prod_mul_distrib]

theorem sum_bernoulli_block_energy_coefficient (q : ℕ) (p : Measure I) [IsProbabilityMeasure p]
    (n : ℕ) :
    (∑ w : Fin n → I,(bernoulliSequence p (futureCylinder w))^2*
      ((S.wordRatio (wordOfBlock w) : ℝ≥0∞)^q)⁻¹)=(S.bernoulliEnergyRatio q p)^n := by
  simp_rw [S.bernoulli_block_energy_coefficient]
  exact (Fintype.sum_pow (fun i => p {i}^2*((Dilation.ratio (S.maps i) : ℝ≥0∞)^q)⁻¹) n).symm

theorem sum_squared_mass_le_bernoulliEnergyRatio (q : ℕ) (p : Measure I) :
    (∑ i : I,p {i}^2)≤S.bernoulliEnergyRatio q p := by
  apply Finset.sum_le_sum
  intro i _
  have hr : (Dilation.ratio (S.maps i) : ℝ≥0∞)≤1 := by exact_mod_cast (S.contracting i).le
  have hpow : (Dilation.ratio (S.maps i) : ℝ≥0∞)^q≤1 := by
    simpa only [one_pow] using pow_le_pow_left' hr q
  have hi : (1 : ℝ≥0∞)≤((Dilation.ratio (S.maps i) : ℝ≥0∞)^q)⁻¹ := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr hpow
  exact (mul_one (p {i}^2)).symm.le.trans (mul_le_mul' le_rfl hi)

end HarmonicMeasure.SelfSimilar.SimilaritySystem

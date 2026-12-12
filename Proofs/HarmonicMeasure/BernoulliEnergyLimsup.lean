module

public import HarmonicMeasure.BernoulliEnergyFinite
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! The exact proved Bernoulli energy identity transfers the actual cross
energy limsup when Gamma tends to zero. The first finitely many stages need
not satisfy Gamma<1: that inequality and finite energy are derived eventually. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

 theorem bernoulli_energy_eventually_ne_top (N : ℕ → ℕ)
    (S : ∀ n,HarmonicMeasure.SelfSimilar.SimilaritySystem (Fin (N n)) X)
    (p : ∀ n,ProbabilityMeasure (Fin (N n))) (q : ℕ)
    (hΓ : Tendsto (fun n => (S n).bernoulliEnergyRatio q (p n : Measure (Fin (N n)))) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,rieszEnergy q ((S n).codedMeasure (bernoulliSequence (p n : Measure (Fin (N n)))))≠∞ := by
  filter_upwards [hΓ.eventually (gt_mem_nhds (show (0 : ENNReal) < 1 by norm_num))] with n hn
  exact (S n).bernoulli_rieszEnergy_ne_top q (p n : Measure (Fin (N n))) hn

 theorem bernoulli_energy_limsup_le (N : ℕ → ℕ)
    (S : ∀ n,HarmonicMeasure.SelfSimilar.SimilaritySystem (Fin (N n)) X)
    (p : ∀ n,ProbabilityMeasure (Fin (N n))) (q : ℕ) (E : ENNReal)
    (hΓ : Tendsto (fun n => (S n).bernoulliEnergyRatio q (p n : Measure (Fin (N n)))) atTop (𝓝 0))
    (hC : limsup (fun n => (S n).bernoulliCrossEnergy q (p n : Measure (Fin (N n)))) atTop ≤ E) :
    limsup (fun n => rieszEnergy q ((S n).codedMeasure
      (bernoulliSequence (p n : Measure (Fin (N n)))))) atTop ≤ E := by
  let C := fun n => (S n).bernoulliCrossEnergy q (p n : Measure (Fin (N n)))
  let Γ := fun n => (S n).bernoulliEnergyRatio q (p n : Measure (Fin (N n)))
  let B := fun n => (1-Γ n)⁻¹
  have hsub : Tendsto (fun n => 1-Γ n) atTop (𝓝 (1 : ENNReal)) := by
    simpa only [Function.comp_def,tsub_zero,Γ] using
      ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0 : ENNReal)).comp hΓ
  have hB : Tendsto B atTop (𝓝 (1 : ENNReal)) := by
    simpa only [B,inv_one] using (tendsto_inv_iff.2 hsub)
  have heq : (fun n => rieszEnergy q ((S n).codedMeasure
      (bernoulliSequence (p n : Measure (Fin (N n)))))) =ᶠ[atTop] C*B := by
    filter_upwards [hΓ.eventually (gt_mem_nhds (show (0 : ENNReal) < 1 by norm_num))] with n hn
    exact (S n).bernoulli_rieszEnergy_formula q (p n : Measure (Fin (N n))) hn
  rw [limsup_congr heq]
  have hbtop : limsup B atTop≠∞ := by rw [hB.limsup_eq];exact ENNReal.one_ne_top
  have hbzero : limsup B atTop≠0 := by rw [hB.limsup_eq];exact one_ne_zero
  have hm := ENNReal.limsup_mul_le' (u := C) (v := B) (Or.inr hbtop) (Or.inr hbzero)
  exact hm.trans (by simpa only [hB.limsup_eq,mul_one,C] using hC)

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.BernoulliEnergyFinite

@[expose] public section


/-! The genuine dimension-normalized Newtonian Bernoulli energy and a genuine
nonpolar attractor witness. The domain Fact(3<=d) is precisely d>=3; q=d-2 is
its exact natural exponent, with no rounding of any real dimension variable. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic HarmonicMeasure.Potential
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [Fact (3≤d)]
local instance : Nonempty (Fin d) := ⟨⟨0,by have hd : 3≤d := Fact.out;omega⟩⟩
variable (S : SimilaritySystem I (Euclidean d))

def bernoulliNewtonianCrossEnergy (p : Measure I) [IsProbabilityMeasure p] : ℝ≥0∞ :=
  ∫⁻ z : (ℕ → I)×(ℕ → I),newtonianKernel d (S.coding z.1) (S.coding z.2) ∂
    ((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross

theorem bernoulliNewtonianCrossEnergy_eq (p : Measure I) [IsProbabilityMeasure p] :
    S.bernoulliNewtonianCrossEnergy p=newtonianCoefficient d*S.bernoulliCrossEnergy (d-2) p := by
  change (∫⁻ z : (ℕ → I)×(ℕ → I),newtonianCoefficient d*S.codingRieszKernel (d-2) z ∂
    ((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross)=_
  exact lintegral_const_mul _ (S.measurable_codingRieszKernel (d-2))

theorem bernoulli_newtonianEnergy_formula (p : Measure I) [IsProbabilityMeasure p]
    (hΓ : S.bernoulliEnergyRatio (d-2) p<1) :
    newtonianEnergy d (S.codedMeasure (bernoulliSequence p))=
      S.bernoulliNewtonianCrossEnergy p/(1-S.bernoulliEnergyRatio (d-2) p) := by
  rw [newtonianEnergy,weightedRieszEnergy_eq,S.bernoulli_rieszEnergy_formula (d-2) p hΓ,
    S.bernoulliNewtonianCrossEnergy_eq]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem bernoulli_newtonianEnergy_ne_top (p : Measure I) [IsProbabilityMeasure p]
    (hΓ : S.bernoulliEnergyRatio (d-2) p<1) :
    newtonianEnergy d (S.codedMeasure (bernoulliSequence p))≠∞ := by
  rw [newtonianEnergy,weightedRieszEnergy_eq]
  exact ENNReal.mul_ne_top (newtonianCoefficient_ne_top d Fact.out)
    (S.bernoulli_rieszEnergy_ne_top (d-2) p hΓ)

theorem bernoulli_newtonianCapacity_ne_zero (p : Measure I) [IsProbabilityMeasure p]
    (hΓ : S.bernoulliEnergyRatio (d-2) p<1) : newtonianCapacityOn d S.attractor≠0 := by
  let β := S.codedMeasure (bernoulliSequence p)
  have hK : MeasurableSet S.attractor := S.attractor_compact.isClosed.measurableSet
  have hfull : β S.attractorᶜ=0 := S.codedMeasure_carried_by_attractor (bernoulliSequence p)
  have hmass : β S.attractor≠0 := by
    have hs : β S.attractor+β S.attractorᶜ=β univ := measure_add_measure_compl hK
    rw [hfull,add_zero,measure_univ] at hs
    rw [hs]
    exact one_ne_zero
  exact weightedCapacity_ne_zero_of_finiteEnergy (newtonianCoefficient d) (d-2)
    β (S.bernoulli_newtonianEnergy_ne_top p hΓ) S.attractor hK hmass

theorem exists_bernoulli_finite_newtonian_probability (p : Measure I) [IsProbabilityMeasure p]
    (hΓ : S.bernoulliEnergyRatio (d-2) p<1) :
    ∃ β : ProbabilityMeasure (Euclidean d),(β : Measure (Euclidean d)) S.attractorᶜ=0 ∧
      newtonianEnergy d (β : Measure (Euclidean d))≠∞ := by
  exact ⟨⟨S.codedMeasure (bernoulliSequence p),inferInstance⟩,
    S.codedMeasure_carried_by_attractor (bernoulliSequence p),S.bernoulli_newtonianEnergy_ne_top p hΓ⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem

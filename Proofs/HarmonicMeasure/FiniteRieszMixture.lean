module

public import RieszBasic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


/-! Actual finite mixtures of actual piece probabilities, with their full
product-integral energy. Changing the first-generation mixture weights does
not replace the internal law on each piece by a new Bernoulli coded law.
The infinite diagonal and zero coefficients are retained exactly. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal BigOperators
namespace HarmonicMeasure.Potential
variable {X I : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [Fintype I]

def finiteRieszMixture (w : I → ENNReal) (ν : I → ProbabilityMeasure X) : Measure X :=
  Measure.sum (fun i => w i • (ν i : Measure X))

theorem finiteRieszMixture_univ (w : I → ENNReal) (ν : I → ProbabilityMeasure X) :
    finiteRieszMixture w ν univ=∑ i,w i := by
  rw [finiteRieszMixture,Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,tsum_fintype]

theorem finiteRieszMixture_probability (w : I → ENNReal) (ν : I → ProbabilityMeasure X)
    (hw : ∑ i,w i=1) : IsProbabilityMeasure (finiteRieszMixture w ν) :=
  ⟨by rw [finiteRieszMixture_univ,hw]⟩

theorem finiteRieszMixture_carried (w : I → ENNReal) (ν : I → ProbabilityMeasure X)
    (T : Set X) (hT : MeasurableSet T) (hν : ∀ i,(ν i : Measure X) Tᶜ=0) :
    finiteRieszMixture w ν Tᶜ=0 := by
  rw [finiteRieszMixture,Measure.sum_apply _ hT.compl]
  simp only [Measure.smul_apply,hν,smul_zero,tsum_zero]

theorem rieszEnergy_finiteRieszMixture (q : ℕ) (w : I → ENNReal) (ν : I → ProbabilityMeasure X) :
    rieszEnergy q (finiteRieszMixture w ν)=
      ∑ ij : I×I,w ij.1*w ij.2*(∫⁻ z,rieszKernel q z.1 z.2 ∂(ν ij.1 : Measure X).prod (ν ij.2 : Measure X)) := by
  unfold rieszEnergy finiteRieszMixture
  simp only [Measure.prod_sum,Measure.prod_smul_left,Measure.prod_smul_right,
    smul_smul,lintegral_sum_measure,lintegral_smul_measure,smul_eq_mul,tsum_fintype]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [mul_comm (w ij.2) (w ij.1)]

end HarmonicMeasure.Potential

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! Actual finite event counts, their exact expectation and Markov bound.
Reuses the kernel-checked inequality in pinned Mathlib's
MeasureTheory.Integral.Lebesgue.Markov, with its source attribution retained.
No independence or expected-count premise is assumed. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X I : Type*} [MeasurableSpace X]

def eventCount (S : Finset I) (A : I → Set X) (x : X) : ℕ :=
  (S.filter (fun i => x∈A i)).card

 theorem eventCount_coe_eq_sum_indicator (S : Finset I) (A : I → Set X) (x : X) :
    (eventCount S A x : ℝ≥0∞)=∑ i∈S,(A i).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  unfold eventCount
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hx : x∈A i <;>simp [hx]

 theorem measurable_eventCount (S : Finset I) (A : I → Set X)
    (hA : ∀ i∈S,MeasurableSet (A i)) : Measurable (eventCount S A) := by
  have heq : eventCount S A=(fun x => ∑ i∈S,if x∈A i then (1 : ℕ) else 0) := by
    funext x
    unfold eventCount
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [heq]
  exact Finset.measurable_sum S (fun i hi => Measurable.ite (hA i hi) measurable_const measurable_const)

 theorem lintegral_eventCount (μ : Measure X) (S : Finset I) (A : I → Set X)
    (hA : ∀ i∈S,MeasurableSet (A i)) :
    (∫⁻ x,(eventCount S A x : ℝ≥0∞) ∂μ)=∑ i∈S,μ (A i) := by
  simp_rw [eventCount_coe_eq_sum_indicator]
  rw [lintegral_finsetSum S (fun i hi => measurable_const.indicator (hA i hi))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [lintegral_indicator (hA i hi),lintegral_one,Measure.restrict_apply_univ]

 theorem measure_large_eventCount_le (μ : Measure X) (S : Finset I) (A : I → Set X)
    (hA : ∀ i∈S,MeasurableSet (A i)) (T : ℝ≥0∞) (hT : T≠0) (hTfin : T≠∞) :
    μ {x | T≤(eventCount S A x : ℝ≥0∞)}≤(∑ i∈S,μ (A i))/T := by
  have hm : Measurable (fun x => (eventCount S A x : ℝ≥0∞)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_eventCount S A hA)
  have hb := meas_ge_le_lintegral_div (μ := μ) hm.aemeasurable hT hTfin
  rwa [lintegral_eventCount μ S A hA] at hb

end HarmonicMeasure.Approximation

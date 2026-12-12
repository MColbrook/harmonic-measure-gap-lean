module

public import HarmonicMeasure.BrownianStoppedUpper
public import HarmonicMeasure.BrownianPathMixture

@[expose] public section


/-! Countably many disjoint actual stopped-past events retain one common
future error bound. Summation uses their actual probability masses; no
independence or finite expected number of restarts is assumed. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_countable_stopped_future_union_upper (d : ℕ) (x : Ambient d)
    {I : Type*} [Countable I]
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (E H : I → Set (ContinuousPath (Ambient d)))
    (hE : ∀ i,MeasurableSet[hτ.measurableSpace] (E i))
    (hDis : Pairwise (Disjoint on E)) (hH : ∀ i,MeasurableSet (H i)) (p : ENNReal)
    (hUpper : ∀ i,∀ᵐ ω ∂(brownianMotionE x).restrict (E i∩{ω | τ ω < ⊤}),
      brownianMotionE (ω ((τ ω).untopD 0)) (H i) ≤ p) :
    brownianMotionE x (⋃ i,(E i∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H i) ≤ p := by
  have hEA (i : I) : MeasurableSet (E i) := hτ.measurableSpace_le _ (hE i)
  have hFinite : MeasurableSet {ω | τ ω < ⊤} := measurableSet_lt hτ.measurable' measurable_const
  have hEf (i : I) : MeasurableSet (E i∩{ω | τ ω < ⊤}) := (hEA i).inter hFinite
  have hDisF : Pairwise (Disjoint on (fun i => E i∩{ω | τ ω < ⊤})) := by
    intro i j hij
    exact (hDis hij).mono inter_subset_left inter_subset_left
  have hSum : (∑' i,brownianMotionE x (E i∩{ω | τ ω < ⊤}))=
      brownianMotionE x (⋃ i,E i∩{ω | τ ω < ⊤}) := (measure_iUnion hDisF hEf).symm
  calc
    _ ≤ ∑' i,brownianMotionE x ((E i∩{ω | τ ω < ⊤})∩
        (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H i) := measure_iUnion_le _
    _ ≤ ∑' i,p*brownianMotionE x (E i∩{ω | τ ω < ⊤}) :=
      ENNReal.tsum_le_tsum (fun i => brownian_stopped_future_event_upper d x τ hτ
        (E i) (hE i) (H i) (hH i) p (hUpper i))
    _ = p*brownianMotionE x (⋃ i,E i∩{ω | τ ω < ⊤}) := by rw [ENNReal.tsum_mul_left,hSum]
    _ ≤ p*1 := by
      gcongr
      exact (measure_mono (subset_univ _)).trans_eq
        (measure_univ (μ := brownianMotionE x))
    _ = p := mul_one _

theorem brownianPathLaw_countable_stopped_future_union_upper
    (d : ℕ) (σ : Measure (Ambient d)) [IsProbabilityMeasure σ]
    {I : Type*} [Countable I]
    (τ : ContinuousPath (Ambient d) → WithTop NNReal)
    (hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ)
    (E H : I → Set (ContinuousPath (Ambient d)))
    (hE : ∀ i,MeasurableSet[hτ.measurableSpace] (E i))
    (hDis : Pairwise (Disjoint on E)) (hH : ∀ i,MeasurableSet (H i)) (p : ENNReal)
    (hUpper : ∀ x : Ambient d,∀ i,
      ∀ᵐ ω ∂(brownianMotionE x).restrict (E i∩{ω | τ ω < ⊤}),
        brownianMotionE (ω ((τ ω).untopD 0)) (H i) ≤ p) :
    brownianPathLaw d σ (⋃ i,(E i∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H i) ≤ p := by
  have hM : MeasurableSet (⋃ i,(E i∩{ω | τ ω < ⊤})∩
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω) ⁻¹' H i) := by
    apply MeasurableSet.iUnion
    intro i
    exact ((hτ.measurableSpace_le _ (hE i)).inter
      (measurableSet_lt hτ.measurable' measurable_const)).inter
      ((hH i).preimage (ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ))
  rw [brownianPathLaw,Measure.bind_apply hM brownianMotionE.measurable.aemeasurable]
  calc
    _ ≤ ∫⁻ _x,p ∂σ := lintegral_mono (fun x =>
      brownian_countable_stopped_future_union_upper d x τ hτ E H hE hDis hH p (hUpper x))
    _ = p := by simp only [lintegral_const,measure_univ,mul_one]

end HarmonicMeasure.Heat

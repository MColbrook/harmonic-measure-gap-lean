module

public import HarmonicMeasure.PathNeighbourhoodHit
public import MarkovProcess.Trajectory.StoppingLtTop
public import Mathlib.MeasureTheory.Integral.Indicator

@[expose] public section


/-! Measurable rational-time oscillation events for the actual source hit.
For every finite path-space measure their probabilities tend to zero. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

def neighbourhoodOscillationEvent (E : Set X) (k ε : ℝ) : Set (ContinuousPath X) :=
  {ω | ContinuousPath.exitTime Eᶜ ω < ⊤}∩
    ⋃ q : ℚ,{ω | ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω <
      (Real.toNNReal (q : ℝ) : ENNReal)}∩
      {ω | (Real.toNNReal (q : ℝ) : ENNReal) < ContinuousPath.exitTime Eᶜ ω}∩
      {ω | ε < dist (ω (Real.toNNReal (q : ℝ)))
        (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal))}

theorem measurableSet_neighbourhoodOscillationEvent
    (E : Set X) (hE : IsClosed E) (k ε : ℝ) :
    MeasurableSet (neighbourhoodOscillationEvent E k ε) := by
  have hT := ContinuousPath.measurable_exitTime Eᶜ hE.isOpen_compl
  have hτ := ContinuousPath.measurable_exitTime (Metric.cthickening k E)ᶜ
    Metric.isClosed_cthickening.isOpen_compl
  have hEval : Measurable (fun ω : ContinuousPath X =>
      ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) := by
    simpa only [ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime] using
      ContinuousPath.measurable_eval_untopD_stoppingTime
        (ContinuousPath.exitTimeTop Eᶜ) (ContinuousPath.isStoppingTime_exitTime Eᶜ hE.isOpen_compl)
  apply (measurableSet_lt hT measurable_const).inter
  apply MeasurableSet.iUnion
  intro q
  have hq : Measurable (fun ω : ContinuousPath X => ω (Real.toNNReal (q : ℝ))) :=
    ContinuousPath.measurable_eval_of_measurable _ measurable_const
  exact ((measurableSet_lt hτ measurable_const).inter
    (measurableSet_lt measurable_const hT)).inter
    (measurableSet_lt measurable_const (hq.dist hEval))

theorem eventually_not_mem_neighbourhoodOscillationEvent
    (E : Set X) (hE : IsClosed E) (ω : ContinuousPath X)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,ω∉neighbourhoodOscillationEvent E (k n) ε := by
  by_cases hfin : ContinuousPath.exitTime Eᶜ ω=⊤
  · apply Eventually.of_forall
    intro n hω
    exact (ne_of_lt hω.1) hfin
  have hOsc := finite_hit_interval_oscillation_eventually_lt E hE ω k hk hfin ε hε
  filter_upwards [hOsc] with n hn
  intro hω
  obtain ⟨q,hq⟩ := mem_iUnion.mp hω.2
  obtain ⟨⟨hLower,hUpper⟩,hLarge⟩ := hq
  change ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω <
    (Real.toNNReal (q : ℝ) : ENNReal) at hLower
  change (Real.toNNReal (q : ℝ) : ENNReal) < ContinuousPath.exitTime Eᶜ ω at hUpper
  change ε < dist (ω (Real.toNNReal (q : ℝ)))
    (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) at hLarge
  have hτfin : ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω≠⊤ :=
    (hLower.trans_le le_top).ne
  have hLow : (ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω).toNNReal ≤
      Real.toNNReal (q : ℝ) := by
    rw [←ENNReal.coe_toNNReal hτfin,ENNReal.coe_lt_coe] at hLower
    exact hLower.le
  have hUp : Real.toNNReal (q : ℝ) ≤ (ContinuousPath.exitTime Eᶜ ω).toNNReal := by
    rw [←ENNReal.coe_toNNReal hfin,ENNReal.coe_lt_coe] at hUpper
    exact hUpper.le
  exact (not_lt_of_ge hLarge.le) (hn _ ⟨hLow,hUp⟩)

theorem measure_neighbourhoodOscillationEvent_tendsto_zero
    (ν : Measure (ContinuousPath X)) [IsFiniteMeasure ν]
    (E : Set X) (hE : IsClosed E) (k : ℕ → ℝ)
    (hk : Tendsto k atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => ν (neighbourhoodOscillationEvent E (k n) ε)) atTop (𝓝 0) := by
  have h : ∀ ω : ContinuousPath X,∀ᶠ n in atTop,
      ω∈neighbourhoodOscillationEvent E (k n) ε ↔ ω∈(∅ : Set (ContinuousPath X)) := by
    intro ω
    exact (eventually_not_mem_neighbourhoodOscillationEvent E hE ω k hk ε hε).mono
      (fun n hn => by simpa only [mem_empty_iff_false,iff_false] using hn)
  simpa only [measure_empty] using
    tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop ν
      (fun n => measurableSet_neighbourhoodOscillationEvent E hE (k n) ε) h

end HarmonicMeasure.Approximation

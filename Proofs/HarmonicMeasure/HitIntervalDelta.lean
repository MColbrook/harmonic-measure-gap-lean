module

public import HarmonicMeasure.HitIntervalOscillation
public import HarmonicMeasure.OscillationDelta

@[expose] public section


/-! The selected decreasing delta controls the literal full closed-interval
oscillation event, with k=o(delta), before choosing a new self-similar system. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

theorem exists_monotone_hit_interval_delta
    (ν : Measure (ContinuousPath X)) [IsFiniteMeasure ν]
    (E : Set X) (hE : IsClosed E) (k : ℕ → NNReal)
    (hkm : Antitone k) (hk : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 0)) :
    ∃ δ : ℕ → ℝ,(∀ n,0 < δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => (k n : ℝ)/δ n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,4*(k n : ℝ) ≤ δ n) ∧
      Tendsto (fun n => ν (hitIntervalOscillationEvent E (k n : ℝ) (δ n/2)))
        atTop (𝓝 0) := by
  obtain ⟨δ,hpos,hm,hzero,hratio,hmesh,herr⟩ :=
    exists_monotone_oscillation_delta ν E hE k hkm hk
  refine ⟨δ,hpos,hm,hzero,hratio,hmesh,?_⟩
  have heq : (fun n => ν (hitIntervalOscillationEvent E (k n : ℝ) (δ n/2)))=
      (fun n => ν (neighbourhoodOscillationEvent E (k n : ℝ) (δ n/2))) := by
    funext n
    rw [hitIntervalOscillationEvent_eq E (k n : ℝ) (δ n/2) (div_nonneg (hpos n).le (by norm_num))]
  rwa [heq]

end HarmonicMeasure.Approximation

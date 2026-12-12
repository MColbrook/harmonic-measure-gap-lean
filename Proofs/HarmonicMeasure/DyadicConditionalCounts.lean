module

public import HarmonicMeasure.DyadicConditional
public import HarmonicMeasure.EventCounts

@[expose] public section


/-! Actual expectation and Markov control of regular levels whose actual
conditional regular mass is too small. The bounds follow from the proved
atom-wise inequality; no expectation hypothesis is introduced. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

def dyadicSmallConditionalCount (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (n M : ℕ) (β : ℝ≥0∞) (x : GridSpace d) : ℕ :=
  eventCount (Finset.Ico n M) (fun j => dyadicConditionalBad d μ t j β) x

 theorem measurable_dyadicSmallConditionalCount (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (n M : ℕ) (β : ℝ≥0∞) : Measurable (dyadicSmallConditionalCount d μ t n M β) :=
  measurable_eventCount _ _ (fun j _ => measurableSet_dyadicConditionalBad d μ t j β)

 theorem sum_measure_dyadicConditionalBad_le (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (S : Finset ℕ) (β : ℝ≥0∞) :
    (∑ j∈S,μ (dyadicConditionalBad d μ t j β))≤(S.card : ℝ≥0∞)*β*μ univ := by
  calc
    _ ≤ ∑ _∈S,β*μ univ := Finset.sum_le_sum (fun j _ => measure_dyadicConditionalBad_le d μ t j β)
    _ = _ := by simp [mul_assoc]

 theorem lintegral_dyadicSmallConditionalCount_le (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (n M : ℕ) (β : ℝ≥0∞) :
    (∫⁻ x,(dyadicSmallConditionalCount d μ t n M β x : ℝ≥0∞) ∂μ)≤
      ((Finset.Ico n M).card : ℝ≥0∞)*β*μ univ := by
  dsimp only [dyadicSmallConditionalCount]
  rw [lintegral_eventCount μ _ _
    (fun j _ => measurableSet_dyadicConditionalBad d μ t j β)]
  exact sum_measure_dyadicConditionalBad_le d μ t _ β

 theorem measure_large_dyadicSmallConditionalCount_le (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (n M : ℕ) (β T : ℝ≥0∞) (hT : T≠0) (hTfin : T≠∞) :
    μ {x | T≤(dyadicSmallConditionalCount d μ t n M β x : ℝ≥0∞)}≤
      (((Finset.Ico n M).card : ℝ≥0∞)*β*μ univ)/T := by
  have hb := measure_large_eventCount_le μ (Finset.Ico n M)
    (fun j => dyadicConditionalBad d μ t j β)
    (fun j _ => measurableSet_dyadicConditionalBad d μ t j β) T hT hTfin
  exact hb.trans (by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (sum_measure_dyadicConditionalBad_le d μ t _ β) le_rfl)

end HarmonicMeasure.Approximation

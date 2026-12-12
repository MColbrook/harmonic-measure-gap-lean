module

public import HarmonicMeasure.MovingCarrierMinimum
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-! Actual weak convergence controls mass on sets in shrinking closed
neighbourhoods of a closed set. No convergence of those moving-set masses
is assumed; the upper bound follows from Portmanteau and continuity above. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem limsup_measure_le_of_shrinking_neighbourhoods
    (ν : FiniteMeasure X) (νn : ℕ → FiniteMeasure X)
    (hWeak : Tendsto νn atTop (𝓝 ν)) (F : Set X) (hF : IsClosed F)
    (A : ℕ → Set X) (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hClose : ∀ᶠ n in atTop,A n⊆Metric.cthickening (k n) F) :
    limsup (fun n => (νn n : Measure X) (A n)) atTop ≤ (ν : Measure X) F := by
  have hMono : Antitone (fun j : ℕ => Metric.cthickening (Approximation.dyadicRadius j) F) :=
    fun i j hij => Metric.cthickening_mono (Approximation.dyadicRadius_antitone hij) F
  have hInf := hMono.measure_iInter
    (μ := (ν : Measure X))
    (fun _ => Metric.isClosed_cthickening.measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top (ν : Measure X) _⟩
  rw [iInter_cthickening_dyadic_eq F hF] at hInf
  rw [hInf]
  apply le_iInf
  intro j
  have hSmall : ∀ᶠ n in atTop,k n < Approximation.dyadicRadius j :=
    hk.eventually_lt_const (Approximation.dyadicRadius_pos j)
  have hBound : ∀ᶠ n in atTop,(νn n : Measure X) (A n) ≤
      (νn n : Measure X) (Metric.cthickening (Approximation.dyadicRadius j) F) := by
    filter_upwards [hClose,hSmall] with n hn hkn
    exact measure_mono (hn.trans (Metric.cthickening_mono hkn.le F))
  exact (limsup_le_limsup hBound).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hWeak Metric.isClosed_cthickening)

end HarmonicMeasure.Potential

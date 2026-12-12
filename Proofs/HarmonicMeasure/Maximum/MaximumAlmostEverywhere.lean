module

public import HarmonicMeasure.Maximum.MaximumActive
public import HarmonicMeasure.Maximum.MaximumRegularity

@[expose] public section


/-! A genuine almost-everywhere uniqueness consequence of Rademacher and
the contact/Hopf proof. The exceptional set is not assumed to be null. -/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

theorem ballMaximum_center_ae_unique (d : ℕ) (hd : 0 < d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0 < r)
    (htrace : ∀ z, 0 < hessianTrace v z) :
    ∀ᵐ y : Ambient d ∂volume,
      ∃! x : Ambient d, x ∈ Metric.closedBall y r ∧ v x = ballMaximum d v r y := by
  filter_upwards [ballMaximum_center_ae_differentiable d v hv r hr] with y hy
  exact ballMaximum_unique_maximizer_of_differentiable d hd v hv r hr y
    (fun z _ => htrace z) hy

end HarmonicMeasure.Contact


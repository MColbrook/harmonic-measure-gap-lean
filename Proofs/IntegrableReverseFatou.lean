module

public import FilterFatouBounds

@[expose] public section


/-! Reverse Fatou with an actual integrable, nonconstant dominator. The
proof reuses the already kernel-checked nonnegative filter Fatou theorem;
no limit or bounded-integral conclusion is assumed. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace HarmonicMeasure.Analytic
variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] [NeBot l]

theorem reverse_fatou_eventually_integral_upper_of_integrable_dominator
    {F : ι → α → ℝ} {G D : α → ℝ}
    (hi : ∀ᶠ i in l,Integrable (F i) μ)
    (hupper : ∀ᶠ i in l,∀ᵐ x ∂μ,F i x≤D x)
    (hD : Integrable D μ) (hG : Integrable G μ) (hGD : ∀ᵐ x ∂μ,G x≤D x)
    (hp : ∀ᵐ x ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ i in l,F i x≤G x+ε) :
    ∀ ε : ℝ,0<ε → ∀ᶠ i in l,(∫ x,F i x ∂μ)≤(∫ x,G x ∂μ)+ε := by
  have hHi : ∀ᶠ i in l,Integrable (fun x => D x-F i x) μ := hi.mono fun _ hii => hD.sub hii
  have hHn : ∀ᶠ i in l,∀ᵐ x ∂μ,0≤D x-F i x :=
    hupper.mono fun _ hii => hii.mono fun _ hx => sub_nonneg.mpr hx
  have hHG : Integrable (fun x => D x-G x) μ := hD.sub hG
  have hHGn : ∀ᵐ x ∂μ,0≤D x-G x := hGD.mono fun _ hx => sub_nonneg.mpr hx
  have hHp : ∀ᵐ x ∂μ,∀ ε : ℝ,0<ε → ∀ᶠ i in l,(D x-G x)-ε≤D x-F i x := by
    filter_upwards [hp] with x hx
    intro ε hε
    exact (hx ε hε).mono fun _ hi => by linarith
  have h := fatou_eventually_integral_of_pointwise_lower hHi hHn hHG hHGn hHp
  intro ε hε
  filter_upwards [hi,h ε hε] with i hii hh
  rw [integral_sub hD hG,integral_sub hD hii] at hh
  linarith

end HarmonicMeasure.Analytic

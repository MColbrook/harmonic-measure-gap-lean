module

public import RadiusRightDerivative
public import HarmonicMeasure.Maximum.MaximumLipschitz

@[expose] public section


/-! Bounds for the genuine right derivative at every positive radius.
The proof takes limits of actual secant slopes, so it also covers corners. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem rightDeriv_le_of_right_lipschitz (q : ℝ → ℝ) (r T M d : ℝ)
    (hrT : r<T) (hD : HasDerivWithinAt q d (Ioi r) r)
    (hLip : ∀ s ∈ Ioo r T, |q s-q r|≤M*(s-r)) : d≤M := by
  have hLim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : r ∉ Ioi r)).mp hD
  apply le_of_tendsto hLim
  have hUpper0 : ∀ᶠ s in 𝓝 r, s<T := Iio_mem_nhds hrT
  have hUpper : ∀ᶠ s in 𝓝[Ioi r] r, s<T :=
    hUpper0.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hUpper] with s hs hst
  rw [slope_def_field]
  apply (div_le_iff₀ (sub_pos.mpr hs)).mpr
  exact (le_abs_self _).trans (hLip s ⟨hs,hst⟩)

theorem actual_rightDeriv_le_gradient_bound (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y₀ y : Ambient d) (S T M r : ℝ)
    (hM : 0≤M) (hgrad : ∀ z ∈ Metric.closedBall y₀ (S+T), ‖gradient v z‖≤M)
    (hy : y ∈ Metric.closedBall y₀ S) (hr : 0<r) (hrT : r<T) :
    radiusRightDerivative d v y r≤M := by
  obtain ⟨C,hC,hD,hinc⟩ := actual_rightDeriv_exists_and_lower_increment d v hv y r r hr le_rfl
  apply rightDeriv_le_of_right_lipschitz (fun s => ballMaximum d v s y) r T M _ hrT (hD r ⟨le_rfl,le_rfl⟩)
  intro s hs
  have h := ballMaximum_abs_sub_le_of_gradient_bound d v hv y₀ y y S T M s r hM hgrad hy hy
    (hr.trans hs.1) hr hs.2.le hrT.le
  simpa only [sub_self,norm_zero,zero_add,abs_of_pos (sub_pos.mpr hs.1)] using h

end HarmonicMeasure.Contact

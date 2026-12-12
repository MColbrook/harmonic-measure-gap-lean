module

public import ExteriorSupremumLimit
public import BallShellVolumeLimit

@[expose] public section


/-! Literal k_R and the exact volume-difference assertion at manuscript243.
The actual fixed-time gradient expansion is invoked and every supremum/polynomial
limit is derived. The canonical wrapper has only the natural compact-source,
positive opening and positive fixed heat-time hypotheses. -/
noncomputable section
open Filter MeasureTheory Set Real Metric
open scoped Topology
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction HarmonicMeasure.Potential

def exteriorGradientScale (d : ℕ) (v : Ambient d → ℝ) (α R : ℝ) : ℝ :=
  exteriorScalarSup d (fun x => ‖gradient v x‖/α) R

theorem vacancy_exterior_gradient_scale_limit (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t α : ℝ} (ht : 0<t) (hα : 0<α) :
    Tendsto (fun R : ℝ => R^(d-1)*exteriorGradientScale d (vacancy d μ t) α R)
      atTop (𝓝 ((μ.real univ/newtonianSphereArea d)/α)) := by
  let _ : NeZero d := ⟨by omega⟩
  have h := (vacancy_gradient_norm_at_infinity d hd μ K hK hμ ht).div_const α
  have hF : Tendsto (fun x : Ambient d => ‖x‖^(d-1)*(‖gradient (vacancy d μ t) x‖/α))
      (cocompact (Ambient d)) (𝓝 ((μ.real univ/newtonianSphereArea d)/α)) := by
    simpa only [mul_div_assoc] using h
  exact exteriorScalarSup_power_limit d (d-1) (by omega)
    (fun x => ‖gradient (vacancy d μ t) x‖/α)
    (fun x => div_nonneg (norm_nonneg _) hα.le) _ hF

theorem vacancy_exterior_gradient_values_eventually_bddAbove
    (d : ℕ) (hd : 3≤d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t α : ℝ} (ht : 0<t) (hα : 0<α) :
    ∀ᶠ R : ℝ in atTop,BddAbove
      (exteriorScalarValues d (fun x => ‖gradient (vacancy d μ t) x‖/α) R) := by
  have h := (vacancy_gradient_norm_at_infinity d hd μ K hK hμ ht).div_const α
  have hF : Tendsto (fun x : Ambient d => ‖x‖^(d-1)*(‖gradient (vacancy d μ t) x‖/α))
      (cocompact (Ambient d)) (𝓝 ((μ.real univ/newtonianSphereArea d)/α)) := by
    simpa only [mul_div_assoc] using h
  exact exteriorScalarValues_eventually_bddAbove d (d-1)
    (fun x => ‖gradient (vacancy d μ t) x‖/α)
    (fun x => div_nonneg (norm_nonneg _) hα.le) _ hF

theorem vacancy_exterior_gradient_scale_div_radius_limit
    (d : ℕ) (hd : 3≤d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t α : ℝ} (ht : 0<t) (hα : 0<α) :
    Tendsto (fun R : ℝ => exteriorGradientScale d (vacancy d μ t) α R/R) atTop (𝓝 0) :=
  power_scaled_shell_ratio_limit d (by omega) _ _
    (vacancy_exterior_gradient_scale_limit d hd μ K hK hμ ht hα)

theorem vacancy_exterior_gradient_volume_limit
    (d : ℕ) (hd : 3≤d) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t α : ℝ} (ht : 0<t) (hα : 0<α) :
    Tendsto (fun R : ℝ => volume.real (ball (0 : Ambient d) R)-
      volume.real (ball (0 : Ambient d)
        (R-exteriorGradientScale d (vacancy d μ t) α R))) atTop (𝓝 (μ.real univ/α)) := by
  let _ : NeZero d := ⟨by omega⟩
  have h := ball_shell_volume_limit d (by omega) _ _
    (vacancy_exterior_gradient_scale_limit d hd μ K hK hμ ht hα)
  have he : newtonianSphereArea d*((μ.real univ/newtonianSphereArea d)/α)=μ.real univ/α := by
    field_simp [ne_of_gt (newtonianSphereArea_pos d (by omega)),ne_of_gt hα]
  rwa [he] at h

theorem canonical_exterior_gradient_volume_limit
    (d : ℕ) (hd : 3≤d) (K : Set (Ambient d)) (hK : IsCompact K)
    {t α : ℝ} (ht : 0<t) (hα : 0<α) :
    Tendsto (fun R : ℝ => volume.real (ball (0 : Ambient d) R)-
      volume.real (ball (0 : Ambient d) (R-exteriorGradientScale d
        (vacancy d (canonicalCapacitaryMeasure d hd K hK) t) α R)))
      atTop (𝓝 ((newtonianCapacityOn d K).toReal/α)) := by
  obtain ⟨g,hfinite,_hregular,hs,_hgmass,hmass,_hrest⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ := hfinite
  have h := vacancy_exterior_gradient_volume_limit d hd
    (canonicalCapacitaryMeasure d hd K hK) K hK hs ht hα
  simpa only [Measure.real_def,hmass] using h

end HarmonicMeasure.Heat

module

public import HarmonicMeasure.CompactSmoothIntegral
public import Mathlib.Tactic

@[expose] public section


/-! Uniform actual C3 bounds for smooth integration against every compactly
carried probability measure. All derivative integrals and bounds are derived
from joint smoothness and compactness, not inserted as hypotheses. -/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace HarmonicMeasure.Annular
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option maxSynthPendingDepth 10

universe u v
variable {X Z : Type u} {Y : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [CompleteSpace Z]

def compactSourcePotential (μ : Measure Y) (F : X × Y → Z) (x : X) : Z := ∫ y,F (x,y) ∂μ

theorem firstPartial_contDiff_infty {F : X × Y → Z} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (HarmonicMeasure.firstPartial F) :=
  (hF.fderiv_right (by simp)).clm_comp contDiff_const

theorem compactSourcePotential_derivative_formulas (F : X × Y → Z) (hF : ContDiff ℝ ∞ F)
    (μ : Measure Y) [IsFiniteMeasure μ] (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ=0) :
    fderiv ℝ (compactSourcePotential μ F)=compactSourcePotential μ (HarmonicMeasure.firstPartial F) ∧
    fderiv ℝ (fderiv ℝ (compactSourcePotential μ F))=
      compactSourcePotential μ (HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial F)) ∧
    fderiv ℝ (fderiv ℝ (fderiv ℝ (compactSourcePotential μ F)))=
      compactSourcePotential μ (HarmonicMeasure.firstPartial
        (HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial F))) := by
  have hF₁ := firstPartial_contDiff_infty hF
  have hF₂ := firstPartial_contDiff_infty hF₁
  have hD₀ (x : X) := HarmonicMeasure.hasFDerivAt_integral_of_compact_carried μ K hK hμ
    (hF.of_le (by simp : (1 : WithTop ℕ∞)≤∞)) x
  have hD₁ (x : X) := HarmonicMeasure.hasFDerivAt_integral_of_compact_carried μ K hK hμ
    (hF₁.of_le (by simp : (1 : WithTop ℕ∞)≤∞)) x
  have hD₂ (x : X) := HarmonicMeasure.hasFDerivAt_integral_of_compact_carried μ K hK hμ
    (hF₂.of_le (by simp : (1 : WithTop ℕ∞)≤∞)) x
  have he₁ : fderiv ℝ (compactSourcePotential μ F)=
      compactSourcePotential μ (HarmonicMeasure.firstPartial F) := funext fun x => (hD₀ x).fderiv
  have he₂ : fderiv ℝ (fderiv ℝ (compactSourcePotential μ F))=
      compactSourcePotential μ (HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial F)) := by
    rw [he₁]
    exact funext fun x => (hD₁ x).fderiv
  refine ⟨he₁,he₂,?_⟩
  rw [he₂]
  exact funext fun x => (hD₂ x).fderiv

theorem uniform_compact_source_integral_bound (F : X × Y → Z) (hF : Continuous F)
    (A : Set X) (K : Set Y) (hA : IsCompact A) (hK : IsCompact K) :
    ∃ C : ℝ,0<C ∧ ∀ (μ : Measure Y),IsProbabilityMeasure μ → μ Kᶜ=0 →
      ∀ x∈A,‖compactSourcePotential μ F x‖≤C := by
  obtain ⟨B,hB⟩ := (hA.prod hK).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  intro μ hprob hμ x hx
  letI : IsProbabilityMeasure μ := hprob
  have hi : Integrable (fun y => F (x,y)) μ :=
    HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
      (hF.comp (continuous_const.prodMk continuous_id))
  have hb : ∀ᵐ y ∂μ,‖F (x,y)‖≤|B|+1 := by
    filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
    exact (hB (x,y) ⟨hx,hy⟩).trans (by linarith [le_abs_self B])
  calc
    ‖compactSourcePotential μ F x‖≤∫ y,‖F (x,y)‖ ∂μ := norm_integral_le_integral_norm _
    _≤∫ _y,|B|+1 ∂μ := integral_mono_ae hi.norm (integrable_const _) hb
    _=|B|+1 := by simp

theorem uniform_compact_source_C3_bound (F : X × Y → Z) (hF : ContDiff ℝ ∞ F)
    (A : Set X) (K : Set Y) (hA : IsCompact A) (hK : IsCompact K) :
    ∃ C : ℝ,0<C ∧ ∀ (μ : Measure Y),IsProbabilityMeasure μ → μ Kᶜ=0 → ∀ x∈A,
      ‖compactSourcePotential μ F x‖≤C ∧ ‖fderiv ℝ (compactSourcePotential μ F) x‖≤C ∧
      ‖fderiv ℝ (fderiv ℝ (compactSourcePotential μ F)) x‖≤C ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (compactSourcePotential μ F))) x‖≤C := by
  have hF₁ := firstPartial_contDiff_infty hF
  have hF₂ := firstPartial_contDiff_infty hF₁
  have hF₃ := firstPartial_contDiff_infty hF₂
  obtain ⟨C₀,hC₀,hB₀⟩ := uniform_compact_source_integral_bound F hF.continuous A K hA hK
  obtain ⟨C₁,hC₁,hB₁⟩ := uniform_compact_source_integral_bound (HarmonicMeasure.firstPartial F) hF₁.continuous A K hA hK
  obtain ⟨C₂,hC₂,hB₂⟩ := uniform_compact_source_integral_bound (HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial F)) hF₂.continuous A K hA hK
  obtain ⟨C₃,hC₃,hB₃⟩ := uniform_compact_source_integral_bound (HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial (HarmonicMeasure.firstPartial F))) hF₃.continuous A K hA hK
  refine ⟨C₀+C₁+C₂+C₃,by positivity,?_⟩
  intro μ hprob hμ x hx
  letI : IsProbabilityMeasure μ := hprob
  obtain ⟨he₁,he₂,he₃⟩ := compactSourcePotential_derivative_formulas F hF μ K hK hμ
  have hb₀ := hB₀ μ hprob hμ x hx
  have hb₁ := hB₁ μ hprob hμ x hx
  have hb₂ := hB₂ μ hprob hμ x hx
  have hb₃ := hB₃ μ hprob hμ x hx
  rw [he₃,he₂,he₁]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end HarmonicMeasure.Annular

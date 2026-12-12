module

public import HarmonicMeasure.Reduction.CurvatureRegularity
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section


/-!
Smooth localisation with arbitrarily small measure on the collar. The proof combines Sébastien Gouëzel's smooth Urysohn construction in Mathlib with continuity of measure on decreasing closed collars.
-/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal
namespace HarmonicMeasure.Heat

theorem measure_closed_collar_real_tendsto_zero (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (F : Set (Ambient d)) (hF : IsClosed F) :
    Tendsto (fun r : ℝ => (μ (cthickening r F\F)).toReal) (𝓝 0) (𝓝 0) := by
  have hth := tendsto_measure_cthickening_of_isClosed
    (μ := μ) ⟨1,by norm_num,measure_ne_top μ _⟩ hF
  have hsub : Tendsto (fun r : ℝ => μ (cthickening r F)-μ F) (𝓝 0) (𝓝 0) := by
    simpa only [tsub_self] using ENNReal.Tendsto.sub hth tendsto_const_nhds
      (Or.inr (measure_ne_top μ F))
  have hcollar : Tendsto (fun r : ℝ => μ (cthickening r F\F)) (𝓝 0) (𝓝 0) := by
    apply hsub.congr
    intro r
    exact (measure_sdiff (self_subset_cthickening F) hF.measurableSet.nullMeasurableSet
      (measure_ne_top μ F)).symm
  simpa only [ENNReal.toReal_zero,Function.comp_def] using (ENNReal.tendsto_toReal (by norm_num : (0 : ℝ≥0∞)≠⊤)).comp hcollar

theorem exists_smooth_cutoff_small_mass_collar (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (F : Set (Ambient d)) (hF : IsCompact F)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (U : Set (Ambient d)) (ψ : Ambient d → ℝ),IsOpen U ∧ ContDiff ℝ ∞ ψ ∧
      HasCompactSupport ψ ∧ (∀ x,0≤ψ x) ∧ (∀ x,ψ x≤1) ∧
      (∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1) ∧ tsupport ψ⊆U ∧ (μ (closure U\F)).toReal≤ε := by
  have hSmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),(μ (cthickening r F\F)).toReal<ε :=
    ((measure_closed_collar_real_tendsto_zero d μ F hF.isClosed).eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
  have hPos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),0<r := self_mem_nhdsWithin
  obtain ⟨r,hr,hMass⟩ := (hPos.and hSmall).exists
  let O := thickening r F
  have hO : IsOpen O := isOpen_thickening
  have hFO : F⊆O := self_subset_thickening hr F
  obtain ⟨U,hU,hFU,hUO,hUc⟩ := exists_open_between_and_isCompact_closure hF hO hFO
  obtain ⟨W,hW,hFW,hWU,_hWc⟩ := exists_open_between_and_isCompact_closure hF hU hFU
  obtain ⟨ψ,hψ,hRange,hSupp,hOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hU isClosed_closure hWU
  have hT : tsupport ψ=closure U := by rw [tsupport,hSupp]
  have hcψ : HasCompactSupport ψ := by rw [HasCompactSupport,hT];exact hUc
  refine ⟨O,ψ,hO,hψ,hcψ,fun x => (hRange (mem_range_self x)).1,
    fun x => (hRange (mem_range_self x)).2,?_,hT ▸ hUO,?_⟩
  · intro y hy
    filter_upwards [hW.mem_nhds (hFW hy)] with x hx
    exact (hOne x).mp (subset_closure hx)
  · have hClosure : closure O⊆cthickening r F :=
      closure_minimal (thickening_subset_cthickening r F) isClosed_cthickening
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (sdiff_subset_sdiff_left hClosure))).trans hMass.le

end HarmonicMeasure.Heat

module

public import AnnularCoreGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-! The literal open-annulus closure and the closed-ball annular piece
agree up to a genuinely proved Lebesgue-null boundary. This permits exact
physical tree covers without silently discarding sphere boundaries. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem image_sphere_volume_zero (w : List I) :
    volume (S.wordMap w '' sphere (0 : Euclidean d) 1)=0 := by
  have hsub : S.wordMap w '' sphere (0 : Euclidean d) 1⊆
      sphere (S.wordMap w 0) (S.wordRatio w : ℝ) := by
    rintro x ⟨y,hy,rfl⟩
    rw [mem_sphere,Dilation.dist_eq,S.wordMap_ratio]
    rw [mem_sphere] at hy
    rw [hy,mul_one]
  exact measure_mono_null hsub (Measure.addHaar_sphere volume _ _)

theorem closedParentAnnulus_sdiff_core_subset_boundary :
    closedParentAnnulus d S\annularCore d S⊆sphere (0 : Euclidean d) 1∪
      ⋃ i : I,S.maps i '' sphere (0 : Euclidean d) 1 := by
  intro x hx
  by_cases hb : x∈ball (0 : Euclidean d) 1
  · have hi : x∈⋃ i : I,S.maps i '' closedBall (0 : Euclidean d) 1 := by
      by_contra hn
      exact hx.2 (subset_closure (show x∈parentAnnulus d S from ⟨hb,hn⟩))
    obtain ⟨i,y,hy,hyx⟩ := mem_iUnion.mp hi
    have hyn : y∉ball (0 : Euclidean d) 1 := by
      intro hyB
      exact hx.1.2 (mem_iUnion.mpr ⟨i,y,hyB,hyx⟩)
    have hyS : y∈sphere (0 : Euclidean d) 1 := by
      rw [mem_sphere]
      apply le_antisymm hy
      exact le_of_not_gt hyn
    exact Or.inr (mem_iUnion.mpr ⟨i,y,hyS,hyx⟩)
  · apply Or.inl
    rw [mem_sphere]
    exact le_antisymm hx.1.1 (le_of_not_gt hb)

theorem closedParentAnnulus_ae_eq_core
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y) :
    closedParentAnnulus d S=ᵐ[volume]annularCore d S := by
  have hNull : volume (closedParentAnnulus d S\annularCore d S)=0 := by
    apply measure_mono_null (closedParentAnnulus_sdiff_core_subset_boundary d S)
    apply measure_union_null (Measure.addHaar_sphere volume _ _)
    apply measure_iUnion_null
    intro i
    simpa only [SimilaritySystem.wordMap,Dilation.coe_comp,Dilation.coe_id,Function.comp_apply,id_eq]
      using image_sphere_volume_zero d S [i]
  apply ae_eq_set.mpr
  refine ⟨hNull,?_⟩
  rw [sdiff_eq_empty.mpr (annularCore_compact_subset d S hHom).2.1,measure_empty]

end HarmonicMeasure.Annular

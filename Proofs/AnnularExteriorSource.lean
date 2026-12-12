module

public import AnnularHomothety

@[expose] public section


/-! Actual exterior charge support on a homothety word domain. The carrier
may be the manuscript's doubled closed parent ball. Every point of the
attractor inside a word-domain image belongs to that word's actual attractor
cylinder; thus the complementary source is carried off that open image. -/
noncomputable section
open Filter Set MeasureTheory
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

def wordExteriorCarrier (D : Set (Euclidean d)) (w : List I) : Set (Euclidean d) :=
  S.attractor∩(S.wordMap w '' D)ᶜ

theorem wordMap_isOpenMap
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) : IsOpenMap (S.wordMap w : Euclidean d → Euclidean d) := by
  have hR : (S.wordRatio w : ℝ)≠0 := by
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_ne_zero (S.wordMap w)
  have he : (S.wordMap w : Euclidean d → Euclidean d)=
      homothetyHomeomorph d (S.wordMap w 0) (S.wordRatio w : ℝ) hR := by
    funext y
    exact wordMap_homothety d S hHom w y
  rw [he]
  exact (homothetyHomeomorph d (S.wordMap w 0) (S.wordRatio w : ℝ) hR).isOpenMap

theorem wordExteriorCarrier_compact
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (D : Set (Euclidean d)) (hD : IsOpen D) (w : List I) :
    IsCompact (wordExteriorCarrier d S D w) :=
  S.attractor_compact.inter_right ((wordMap_isOpenMap d S hHom w) D hD).isClosed_compl

theorem exterior_restriction_carried (ν : Measure (ℕ → I))
    (D : Set (Euclidean d)) (hD : D⊆S.carrier) (w : List I) :
    ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)) (wordExteriorCarrier d S D w)ᶜ=0 := by
  have hK : ∀ᵐ x ∂(S.codedMeasure ν),x∈S.attractor :=
    ae_iff.mpr (S.codedMeasure_carried_by_attractor ν)
  have hc : ∀ᵐ x ∂((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)),
      x∈wordExteriorCarrier d S D w := by
    filter_upwards [ae_restrict_of_ae hK,
      ae_restrict_mem (S.attractorCylinder_compact w).measurableSet.compl] with x hxK hxOut
    refine ⟨hxK,?_⟩
    rintro ⟨y,hy,rfl⟩
    apply hxOut
    rw [←S.attractor_inter_cylinderSet]
    exact ⟨hxK,y,hD hy,rfl⟩
  exact ae_iff.mp hc

theorem wordMap_notMem_exteriorCarrier (D : Set (Euclidean d)) (w : List I)
    (y : Euclidean d) (hy : y∈D) : S.wordMap w y∉wordExteriorCarrier d S D w := by
  intro h
  exact h.2 ⟨y,hy,rfl⟩

end HarmonicMeasure.Annular

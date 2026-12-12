module

public import AnnularExteriorSource

@[expose] public section


/-! Construction of the actual normalized harmonic word family. Local
smoothness and harmonicity of literal H_w are conclusions of exterior
source localization and the exact cancellation identity. No desired H_w
regularity, harmonicity, potential bound or normalization is assumed. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem wordMap_contDiff
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (w : List I) : ContDiff ℝ (⊤ : ℕ∞) (S.wordMap w : Euclidean d → Euclidean d) := by
  have he : (S.wordMap w : Euclidean d → Euclidean d)=
      (fun y => S.wordMap w 0+(S.wordRatio w : ℝ) • y) :=
    funext (wordMap_homothety d S hHom w)
  rw [he]
  fun_prop

theorem exterior_word_potential_contDiffOn (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (D : Set (Euclidean d)) (hD : IsOpen D) (hDS : D⊆S.carrier) (w : List I) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (newtonianPotential d ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ))
        (S.wordMap w y)).toReal) D := by
  have hK := wordExteriorCarrier_compact d S hHom D hD w
  have hμ := exterior_restriction_carried d S ν D hDS w
  have hP := newtonianPotential_contDiffOn_compl d hd
    ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)) (wordExteriorCarrier d S D w) hK hμ
  exact hP.comp (wordMap_contDiff d S hHom w).contDiffOn
    (fun y hy => wordMap_notMem_exteriorCarrier d S D w y hy)

theorem exterior_word_potential_harmonic (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (D : Set (Euclidean d)) (hD : IsOpen D) (hDS : D⊆S.carrier) (w : List I)
    (y : Euclidean d) (hy : y∈D) :
    Δ (fun x => (newtonianPotential d ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ))
      (S.wordMap w x)).toReal) y=0 := by
  have hK := wordExteriorCarrier_compact d S hHom D hD w
  have hμ := exterior_restriction_carried d S ν D hDS w
  have he : (S.wordMap w : Euclidean d → Euclidean d)=
      (fun x => S.wordMap w 0+(S.wordRatio w : ℝ) • x) :=
    funext (wordMap_homothety d S hHom w)
  have hnot := wordMap_notMem_exteriorCarrier d S D w y hy
  rw [he] at hnot ⊢
  exact newtonianPotential_homothety_harmonic d hd
    ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)) (wordExteriorCarrier d S D w) hK hμ
    (S.wordMap w 0) (S.wordRatio w : ℝ) y hnot

theorem normalizedCylinderHarmonicCandidate_contDiffOn (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (D : Set (Euclidean d)) (hD : IsOpen D) (hDS : D⊆S.carrier) (w : List I) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedCylinderHarmonicCandidate d S ν w) D := by
  have hP := exterior_word_potential_contDiffOn d S hd hHom ν D hD hDS w
  have he : EqOn (normalizedCylinderHarmonicCandidate d S ν w)
      (fun y => ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
        (((newtonianCapacityOn d S.attractor)⁻¹).toReal-
          (newtonianPotential d ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)) (S.wordMap w y)).toReal)) D :=
    fun y _hy => normalizedCylinderHarmonicCandidate_exterior d S hd ν hcap hE w y
  exact (contDiffOn_congr he).2 (contDiffOn_const.mul (contDiffOn_const.sub hP))

theorem normalizedCylinderHarmonicCandidate_laplacian (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (D : Set (Euclidean d)) (hD : IsOpen D) (hDS : D⊆S.carrier) (w : List I)
    (y : Euclidean d) (hy : y∈D) : Δ (normalizedCylinderHarmonicCandidate d S ν w) y=0 := by
  let P : Euclidean d → ℝ := fun x =>
    (newtonianPotential d ((S.codedMeasure ν).restrict ((S.attractorCylinder w)ᶜ)) (S.wordMap w x)).toReal
  let a : ℝ := (S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w)
  let C : ℝ := ((newtonianCapacityOn d S.attractor)⁻¹).toReal
  have hP : ContDiffAt ℝ 2 P y :=
    (((exterior_word_potential_contDiffOn d S hd hHom ν D hD hDS w) y hy).contDiffAt
      (hD.mem_nhds hy)).of_le (by norm_num)
  have he : normalizedCylinderHarmonicCandidate d S ν w=(a • ((fun _ : Euclidean d => C)-P)) := by
    funext x
    exact normalizedCylinderHarmonicCandidate_exterior d S hd ν hcap hE w x
  have hQ : ContDiffAt ℝ 2 ((fun _ : Euclidean d => C)-P) y := contDiffAt_const.sub hP
  have hS : Δ (a • ((fun _ : Euclidean d => C)-P)) y=
      a • (Δ ((fun _ : Euclidean d => C)-P) y) := laplacian_smul a hQ
  have hSub : Δ ((fun _ : Euclidean d => C)-P) y=
      Δ (fun _ : Euclidean d => C) y-Δ P y :=
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Euclidean d => C) y).laplacian_sub hP
  have hz : Δ P y=0 := exterior_word_potential_harmonic d S hd hHom ν D hD hDS w y hy
  rw [he,hS,hSub]
  simp only [laplacian_const,Pi.zero_apply,hz,sub_self,smul_zero]

theorem actual_normalized_harmonic_word_family (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedCylinderHarmonicCandidate d S ν w) (ball 0 2) ∧
      (∀ y∈ball (0 : Euclidean d) 2,Δ (normalizedCylinderHarmonicCandidate d S ν w) y=0) ∧
      (∀ y,0≤normalizedCylinderHarmonicCandidate d S ν w y) ∧
      Integrable (normalizedCylinderHarmonicCandidate d S ν w) (S.codedMeasure ν) ∧
      (∫ y,normalizedCylinderHarmonicCandidate d S ν w y ∂(S.codedMeasure ν))=
        ((newtonianCapacityOn d S.attractor)⁻¹).toReal := by
  refine ⟨normalizedCylinderHarmonicCandidate_contDiffOn d S hd hHom ν hcap hE _ isOpen_ball hB w,?_,
    normalizedCylinderHarmonicCandidate_nonnegative d S hd ν hcap hE w,?_⟩
  · exact fun y hy => normalizedCylinderHarmonicCandidate_laplacian d S hd hHom ν hcap hE _ isOpen_ball hB w y hy
  · exact normalizedCylinderHarmonicCandidate_integral d S hd ν hcap hE w hp

end HarmonicMeasure.Annular

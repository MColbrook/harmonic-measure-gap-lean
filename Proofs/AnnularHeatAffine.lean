module

public import HeatAffineTransport
public import AnnularHomothety
public import AnnularParentRecurrence
public import AnnularLocalIntegral
public import CodedHeatSourceData

@[expose] public section


/-! Literal word heat functions equal the actual rescaled root heat function.
This derives individual positivity and the exact physical annular rescaling
needed for spatial aggregation, with no heat-scaling premise. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Contact
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_Uw_affine_root_identity (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (w : List I) (y : Euclidean d) :
    normalizedCylinderVacancy d S ν w y=
      ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
        normalizedCylinderVacancy d S ν [] (S.wordMap w y) := by
  rw [actual_Uw_root]
  rfl

theorem actual_word_heat_affine_root_identity
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (w : List I) (η : ℝ) (hη : 0<η) (y : Euclidean d) :
    normalizedHeatVacancy d S ν w η y=
      ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
        normalizedHeatVacancy d S ν [] ((S.wordRatio w : ℝ)^2*η) (S.wordMap w y) := by
  have hR : 0<(S.wordRatio w : ℝ) := by
    rw [←S.wordMap_ratio];exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  have he : normalizedCylinderVacancy d S ν w=(fun x =>
      ((S.wordRatio w : ℝ)^(d-2)/(S.codedMeasure ν).real (S.attractorCylinder w))*
        normalizedCylinderVacancy d S ν [] (S.wordMap w 0+(S.wordRatio w : ℝ) • x)) := by
    funext x
    rw [actual_Uw_affine_root_identity,wordMap_homothety d S hHom w x]
  unfold normalizedHeatVacancy
  rw [he,heatConvolution_positive_homothety d _ (normalizedCylinderVacancy_measurable d S ν [])
    _ _ _ _ hR hη,←wordMap_homothety d S hHom w y]

theorem actual_word_heat_positive (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : 0<(S.codedMeasure ν).real (S.attractorCylinder w))
    (η : ℝ) (hη : 0<η) (y : Euclidean d) : 0<normalizedHeatVacancy d S ν w η y := by
  have hR : 0<(S.wordRatio w : ℝ) := by
    rw [←S.wordMap_ratio];exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  rw [actual_word_heat_affine_root_identity d S hHom ν w η hη y]
  exact mul_pos (div_pos (pow_pos hR _) hp)
    ((Heat.coded_root_heat_source_data d S hd ν hcap hE (mul_pos (sq_pos_of_pos hR) hη)).2.1 (S.wordMap w y))

theorem actual_root_heat_eq_word_rescale
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (w : List I) (hp : 0<(S.codedMeasure ν).real (S.attractorCylinder w))
    (ρ : ℝ) (hρ : 0<ρ) :
    normalizedHeatVacancy d S ν [] (ρ^2)=annularRescale d
      (normalizedHeatVacancy d S ν w (ρ^2/(S.wordRatio w : ℝ)^2))
      (S.wordMap w 0) (S.wordRatio w : ℝ)
      ((S.codedMeasure ν).real (S.attractorCylinder w)/(S.wordRatio w : ℝ)^(d-2)) := by
  have hR : 0<(S.wordRatio w : ℝ) := by
    rw [←S.wordMap_ratio];exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  funext x
  unfold annularRescale
  rw [actual_word_heat_affine_root_identity d S hHom ν w _
    (div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hR))]
  have ht : (S.wordRatio w : ℝ)^2*(ρ^2/(S.wordRatio w : ℝ)^2)=ρ^2 := by
    field_simp
  have hx : S.wordMap w ((S.wordRatio w : ℝ)⁻¹ • (x-S.wordMap w 0))=x := by
    rw [wordMap_homothety d S hHom w,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    abel
  rw [ht,hx]
  field_simp

end HarmonicMeasure.Annular

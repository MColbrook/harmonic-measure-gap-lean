module

public import ActualAnnularGradientLoss
public import AnnularSpatialLoss
public import AnnularIntegral
public import AnnularHeatTimes

@[expose] public section


/-! Full actual small-gradient energy on each physical ancestor annulus,
with the exact coded-cylinder mass factor. The reference bad piece includes
closed-annulus/core boundary leftovers, which are a.e. null by the checked
sphere-boundary proof. This makes later finite covering pointwise exact. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_each_spatial_annular_small_gradient_loss (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∀ ε : ℝ,0<ε → ∃ β : ℝ,0<β ∧ ∀ ρ : ℝ,0<ρ → ∀ w : List I,
      ρ<(S.wordRatio w : ℝ) →
      let u := normalizedHeatVacancy d S ν w (wordHeatTime S ρ w)
      let D := closedParentAnnulus d S∩((annularCore d S)ᶜ∪{y : Euclidean d | ‖gradient u y‖<β})
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) (S.wordMap w '' D) ∧
      (∫ x in S.wordMap w '' D,energyWeight v x+‖rawHessian v x‖)≤
        (S.codedMeasure ν).real (S.attractorCylinder w)*ε := by
  intro ε hε
  obtain ⟨β,hβ,hLoss⟩ := actual_annular_uniform_small_gradient_loss d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower ε hε
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  refine ⟨β,hβ,?_⟩
  intro ρ hρ w hw
  dsimp only
  have hR : 0<(S.wordRatio w : ℝ) := actual_wordRatio_pos S w
  let η : ℝ := wordHeatTime S ρ w
  have hη : 0<η := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hR)
  have hη1 : η≤1 := by
    apply (div_le_one (sq_pos_of_pos hR)).mpr
    nlinarith
  let u := normalizedHeatVacancy d S ν w η
  let D : Set (Euclidean d) := closedParentAnnulus d S∩((annularCore d S)ᶜ∪{y : Euclidean d | ‖gradient u y‖<β})
  have hu : ContDiff ℝ 2 u :=
    (actual_normalized_heat_contDiff_three d S hd ν hcap hE w η hη).of_le (by norm_num)
  have hAE : D=ᵐ[volume]annularCore d S∩{y : Euclidean d | ‖gradient u y‖<β} := by
    filter_upwards [closedParentAnnulus_ae_eq_core d S hHom] with y hy
    change (y∈closedParentAnnulus d S ∧ (y∉annularCore d S ∨ ‖gradient u y‖<β))=
      (y∈annularCore d S ∧ ‖gradient u y‖<β)
    rw [hy]
    by_cases hc : y∈annularCore d S <;> simp only [hc,not_true_eq_false,not_false_eq_true,false_or,true_or,true_and,false_and]
  have hRestrict := Measure.restrict_congr_set hAE
  have hi : IntegrableOn (fun y => ‖rawHessian u y‖+energyWeight u y) D := by
    change Integrable _ (volume.restrict D)
    rw [hRestrict]
    exact (hLoss w η hη hη1).1
  have hI : (∫ y in D,‖rawHessian u y‖+energyWeight u y)≤ε := by
    change (∫ y,‖rawHessian u y‖+energyWeight u y ∂volume.restrict D)≤ε
    rw [hRestrict]
    exact (hLoss w η hη hη1).2
  have hD : MeasurableSet D :=
    (closedParentAnnulus_compact d S hHom).measurableSet.inter
      (isClosed_closure.measurableSet.compl.union
        (measurableSet_lt (arbitrary_gradient_measurable d u).norm measurable_const))
  have hScaleI := annularRescale_hessian_energy_integrableOn d u hu
    (S.wordMap w 0) (S.wordRatio w : ℝ) ((S.codedMeasure ν).real (S.attractorCylinder w)/(S.wordRatio w : ℝ)^(d-2))
    hR (div_pos (hMass w) (pow_pos hR _)) D hD hi
  have hScale := annularRescale_mass_factor d (by omega) u hu
    (S.wordMap w 0) (S.wordRatio w : ℝ) ((S.codedMeasure ν).real (S.attractorCylinder w)) hR (hMass w) D
  have hMap : (fun y => S.wordMap w 0+(S.wordRatio w : ℝ) • y)=(S.wordMap w : Euclidean d → Euclidean d) :=
    (funext (wordMap_homothety d S hHom w)).symm
  have hRoot := actual_root_heat_eq_word_rescale d S hHom ν w (hMass w) ρ hρ
  change normalizedHeatVacancy d S ν [] (ρ^2)=annularRescale d u _ _ _ at hRoot
  rw [hMap,←hRoot] at hScaleI hScale
  refine ⟨by simpa only [add_comm] using hScaleI,?_⟩
  have hle := hScale.trans_le (mul_le_mul_of_nonneg_left hI (hMass w).le)
  simpa only [add_comm] using hle

end HarmonicMeasure.Annular

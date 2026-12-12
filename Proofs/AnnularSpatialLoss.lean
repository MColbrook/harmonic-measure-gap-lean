module

public import AnnularBadHessianLoss
public import AnnularBoundaryNull
public import AnnularBadRescale

@[expose] public section


/-! Genuine uniform local C3 estimates for every word and every heat time
in (0,1], including a common open neighbourhood of the literal annular core.
The same actual hypotheses as the manuscript normalization are used. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff Laplacian BoundedContinuousFunction
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_each_spatial_annular_bad_loss (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∀ ε : ℝ,0<ε → ∃ C : ℝ,1≤C ∧ ∀ ρ : ℝ,0<ρ → ∀ w : List I,
      ρ<(S.wordRatio w : ℝ) →
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      let A := (S.wordMap w '' closedParentAnnulus d S)∩{y | C*energyWeight v y<‖rawHessian v y‖}
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) A ∧
        (∫ x in A,energyWeight v x+‖rawHessian v x‖)≤
          (S.codedMeasure ν).real (S.attractorCylinder w)*ε := by
  intro ε hε
  obtain ⟨C,hC,hLoss⟩ := actual_annular_uniform_bad_hessian_loss d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower ε hε
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  refine ⟨C,hC,?_⟩
  intro ρ hρ w hw
  dsimp only
  have hR : 0<(S.wordRatio w : ℝ) := by
    rw [←S.wordMap_ratio];exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  let η : ℝ := ρ^2/(S.wordRatio w : ℝ)^2
  have hη : 0<η := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hR)
  have hη1 : η≤1 := by
    apply (div_le_one (sq_pos_of_pos hR)).mpr
    nlinarith
  let u := normalizedHeatVacancy d S ν w η
  let D : Set (Euclidean d) := {y | C*energyWeight u y<‖rawHessian u y‖}
  have hu : ContDiff ℝ 2 u :=
    (actual_normalized_heat_contDiff_three d S hd ν hcap hE w η hη).of_le (by norm_num)
  have hAE : closedParentAnnulus d S∩D=ᵐ[volume]annularCore d S∩D :=
    ae_eq_set_inter (closedParentAnnulus_ae_eq_core d S hHom) Filter.EventuallyEq.rfl
  have hRestrict := Measure.restrict_congr_set hAE
  have hi : IntegrableOn (fun y => ‖rawHessian u y‖+energyWeight u y) (closedParentAnnulus d S∩D) := by
    change Integrable _ (volume.restrict (closedParentAnnulus d S∩D))
    rw [hRestrict]
    simpa only [add_comm,IntegrableOn,u,D] using (hLoss w η hη hη1).1
  have hI : (∫ y in closedParentAnnulus d S∩D,‖rawHessian u y‖+energyWeight u y)≤ε := by
    change (∫ y,‖rawHessian u y‖+energyWeight u y ∂volume.restrict (closedParentAnnulus d S∩D))≤ε
    rw [hRestrict]
    simpa only [add_comm] using (hLoss w η hη hη1).2
  have hScale := annularRescale_badHessian_mass_factor d (by omega) u hu
    (closedParentAnnulus d S) (closedParentAnnulus_compact d S hHom).measurableSet
    (S.wordMap w 0) (S.wordRatio w : ℝ) ((S.codedMeasure ν).real (S.attractorCylinder w)) C
    hR (hMass w) hi
  have hMap : (fun y => S.wordMap w 0+(S.wordRatio w : ℝ) • y)=(S.wordMap w : Euclidean d → Euclidean d) :=
    (funext (wordMap_homothety d S hHom w)).symm
  have hRoot := actual_root_heat_eq_word_rescale d S hHom ν w (hMass w) ρ hρ
  change normalizedHeatVacancy d S ν [] (ρ^2)=annularRescale d u _ _ _ at hRoot
  dsimp only at hScale
  rw [hMap,←hRoot] at hScale
  refine ⟨by simpa only [add_comm] using hScale.1,?_⟩
  have hle := hScale.2.trans_le (mul_le_mul_of_nonneg_left hI (hMass w).le)
  simpa only [add_comm] using hle

end HarmonicMeasure.Annular

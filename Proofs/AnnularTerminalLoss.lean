module

public import AnnularSpatialLoss
public import BadHessianBound
public import AnnularHeatTimes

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

theorem actual_terminal_word_bad_loss (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) (T : ℝ) (hT : 1≤T) :
    ∃ M : ℝ,0≤M ∧ ∀ C : ℝ,1≤C → ∀ w : List I,∀ η∈Icc (1 : ℝ) T,
      let v := normalizedHeatVacancy d S ν w η
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖)
        (closedBall (0 : Euclidean d) 1∩{y | C*energyWeight v y<‖rawHessian v y‖}) ∧
      (∫ x in closedBall (0 : Euclidean d) 1∩{y | C*energyWeight v y<‖rawHessian v y‖},
        energyWeight v x+‖rawHessian v x‖)≤M := by
  obtain ⟨B,hBpos,hAll⟩ := actual_normalized_heat_uniform_C3_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower 1 T 1 (by norm_num) hT (by norm_num)
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  refine ⟨2*B*volume.real (closedBall (0 : Euclidean d) 1),by positivity,?_⟩
  intro C hC w η hη
  let v := normalizedHeatVacancy d S ν w η
  have hv : ContDiff ℝ 3 v := actual_normalized_heat_contDiff_three d S hd ν hcap hE w η (lt_of_lt_of_le zero_lt_one hη.1)
  apply badHessian_literal_integral_le_uniform d v hv.continuous.measurable _ (isCompact_closedBall _ _)
    (fun x _ => actual_word_heat_positive d S hd hHom ν hcap hE w (hMass w) η
      (lt_of_lt_of_le zero_lt_one hη.1) x) B hBpos.le _ C hC
  intro x hx
  rw [rawHessian_norm_eq_nested d v x (hv.contDiffAt.of_le (by norm_num))]
  apply (nested_derivative_norms_le_of_iterated v x B _).2.2.1
  intro n hn
  exact hAll w η hη x (by simpa only [mem_closedBall,dist_zero_right] using hx) n hn

theorem actual_each_spatial_terminal_bad_loss (hd : 3≤d)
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
    ∃ M : ℝ,0≤M ∧ ∀ C : ℝ,1≤C → ∀ ρ : ℝ,0<ρ → ∀ w∈stoppedWords S ρ,
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      let A := (S.wordMap w '' closedBall (0 : Euclidean d) 1)∩{y | C*energyWeight v y<‖rawHessian v y‖}
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) A ∧
      (∫ x in A,energyWeight v x+‖rawHessian v x‖)≤(S.codedMeasure ν).real (S.attractorCylinder w)*M := by
  obtain ⟨rmin,hrmin,hrmin1,_hMin,_hAttain,hTime⟩ := actual_stopped_heat_time_compact_range S
  let T : ℝ := 1/rmin^2
  have hT : 1≤T := by
    apply (le_div_iff₀ (sq_pos_of_pos hrmin)).mpr
    nlinarith
  obtain ⟨M,hM,hLoss⟩ := actual_terminal_word_bad_loss d S hd hHom hB hHalf hInto ν hcap hE p hp hp1 hlower T hT
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  refine ⟨M,hM,?_⟩
  intro C hC ρ hρ w hw
  dsimp only
  have hR : 0<(S.wordRatio w : ℝ) := actual_wordRatio_pos S w
  let η : ℝ := wordHeatTime S ρ w
  have hη : η∈Icc (1 : ℝ) T := hTime ρ hρ w hw
  let u := normalizedHeatVacancy d S ν w η
  have hu : ContDiff ℝ 2 u :=
    (actual_normalized_heat_contDiff_three d S hd ν hcap hE w η (lt_of_lt_of_le zero_lt_one hη.1)).of_le (by norm_num)
  have hi : IntegrableOn (fun y => ‖rawHessian u y‖+energyWeight u y)
      (closedBall (0 : Euclidean d) 1∩{y | C*energyWeight u y<‖rawHessian u y‖}) := by
    simpa only [add_comm,u] using (hLoss C hC w η hη).1
  have hI : (∫ y in closedBall (0 : Euclidean d) 1∩{y | C*energyWeight u y<‖rawHessian u y‖},
      ‖rawHessian u y‖+energyWeight u y)≤M := by
    simpa only [add_comm,u] using (hLoss C hC w η hη).2
  have hScale := annularRescale_badHessian_mass_factor d (by omega) u hu
    (closedBall (0 : Euclidean d) 1) measurableSet_closedBall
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

module

public import NewtonianRadialDerivative
public import RootExteriorHeat
public import HarmonicMeasure.Reduction.CurvatureRegularity

@[expose] public section


/-! Genuine strict exterior gradient and uniform compact-annulus lower bound
for the literal coded equilibrium vacancy. No gradient bound is assumed. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_root_vacancy_exterior_eventuallyEq (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (x : Euclidean d) (hx : 1≤‖x‖) :
    normalizedCylinderVacancy d S ν []=ᶠ[𝓝 x]
      (fun z => ((newtonianCapacityOn d S.attractor)⁻¹).toReal-
        cutNewtonianPotential d (1/16) (S.codedMeasure ν) z) := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ)<1/8)] with y hy
  have hyx : ‖x-y‖<(1/8 : ℝ) := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
  have hyLo : (7/8 : ℝ)<‖y‖ := by linarith [norm_le_norm_sub_add x y]
  have hsep : ∀ z∈S.attractor,2*(1/16 : ℝ)≤‖y-z‖ := by
    intro z hz
    have hzN : ‖z‖≤(1/2 : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hHalf hz
    linarith [norm_le_norm_sub_add y z]
  have hPot := (newtonianPotential_eq_of_separated d hd (by norm_num : (0 : ℝ)<1/16)
    (S.codedMeasure ν) S.attractor S.attractor_compact (S.codedMeasure_carried_by_attractor ν) y hsep).2.2
  rw [actual_Uw_root,hPot]

theorem actual_root_vacancy_exterior_gradient_lower (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (R : ℝ) :
    ∃ b : ℝ,0<b ∧ ∀ x : Euclidean d,1≤‖x‖ → ‖x‖≤R →
      b≤‖gradient (normalizedCylinderVacancy d S ν []) x‖ := by
  let g : Euclidean d → ℝ := fun z => ((newtonianCapacityOn d S.attractor)⁻¹).toReal-
    cutNewtonianPotential d (1/16) (S.codedMeasure ν) z
  have hCut := cutNewtonianPotential_contDiff d (by norm_num : (0 : ℝ)<1/16)
    (S.codedMeasure ν) S.attractor S.attractor_compact (S.codedMeasure_carried_by_attractor ν)
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.sub hCut
  have hGc : Continuous (fun x : Euclidean d => ‖gradient g x‖) := by
    exact ((toDual ℝ (Euclidean d)).symm.continuous.comp (hg.continuous_fderiv (by simp))).norm
  have hpos (x : Euclidean d) (hx : 1≤‖x‖) : 0<‖gradient g x‖ := by
    have hD : fderiv ℝ g x= -fderiv ℝ (cutNewtonianPotential d (1/16) (S.codedMeasure ν)) x :=
      fderiv_const_sub ((newtonianCapacityOn d S.attractor)⁻¹).toReal
    have hRad := cutNewtonianPotential_radial_derivative_negative d hd (S.codedMeasure ν)
      S.attractor S.attractor_compact (S.codedMeasure_carried_by_attractor ν) hHalf x hx
    apply norm_pos_iff.mpr
    intro hzero
    have hdz : fderiv ℝ g x=0 := by rw [←toDual_gradient,hzero,map_zero]
    have he := congrArg (fun L : Euclidean d →L[ℝ] ℝ => L x) hD
    rw [hdz] at he
    simp only [zero_apply,neg_apply] at he
    linarith
  let A : Set (Euclidean d) := closedBall 0 R∩{x : Euclidean d | 1≤‖x‖}
  have hA : IsCompact A := (isCompact_closedBall (0 : Euclidean d) R).inter_right
    (isClosed_le continuous_const continuous_norm)
  obtain ⟨b,hb,hbAll⟩ := hA.exists_forall_le' hGc.continuousOn (fun x hx => hpos x hx.2)
  refine ⟨b,hb,?_⟩
  intro x hxLo hxHi
  rw [(actual_root_vacancy_exterior_eventuallyEq d S hd hHalf ν x hxLo).gradient_eq]
  exact hbAll x ⟨by simpa only [mem_closedBall,dist_zero_right] using hxHi,hxLo⟩

end HarmonicMeasure.Annular

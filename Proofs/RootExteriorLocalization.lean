module

public import CompactSmoothGlobalBounds
public import NewtonianOffSource
public import AnnularPositiveHeatCore
public import AnnularParentRecurrence

@[expose] public section


/-! A genuinely constructed compact smooth root-vacancy localization on
any bounded exterior annulus. It uses a fixed globally smooth Newtonian
cut profile, with exact off-source equality proved before differentiation. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar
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

theorem actual_root_exterior_localization (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν] (R : ℝ) (hR : 1≤R) :
    ∃ L : Euclidean d → ℝ,ContDiff ℝ (⊤ : ℕ∞) L ∧ HasCompactSupport L ∧
      ∃ M : ℝ,0<M ∧ (∀ x,∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n L x‖≤M) ∧
        ∀ x : Euclidean d,1≤‖x‖ → ‖x‖≤R → ∀ y,‖x-y‖<(1/8 : ℝ) →
          normalizedCylinderVacancy d S ν [] y=L y := by
  let I₀ : ℝ := ((newtonianCapacityOn d S.attractor)⁻¹).toReal
  let L : Euclidean d → ℝ := fun y => dirichletCutoff d (R+1) y*
    (I₀-cutNewtonianPotential d (1/16) (S.codedMeasure ν) y)
  have hCut := cutNewtonianPotential_contDiff d (by norm_num : (0 : ℝ)<1/16)
    (S.codedMeasure ν) S.attractor S.attractor_compact (S.codedMeasure_carried_by_attractor ν)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    (dirichletCutoff_contDiff d (R+1)).mul (contDiff_const.sub hCut)
  have hχComp := dirichletCutoff_hasCompactSupport d (by linarith : 0<R+1)
  have hComp : HasCompactSupport L := hχComp.isCompact.of_isClosed_subset isClosed_closure tsupport_mul_subset_left
  obtain ⟨M,hM,hBound⟩ := compact_smooth_global_C3_bound L hL hComp
  refine ⟨L,hL,hComp,M,hM,hBound,?_⟩
  intro x hxLo hxHi y hxy
  have hyHi : ‖y‖≤R+1 := by
    have h := norm_le_norm_sub_add y x
    have hnorm : ‖y-x‖<(1/8 : ℝ) := by simpa only [norm_sub_rev] using hxy
    linarith
  have hyLo : (7/8 : ℝ)<‖y‖ := by
    have h := norm_le_norm_sub_add x y
    linarith
  have hsep : ∀ z∈S.attractor,2*(1/16 : ℝ)≤‖y-z‖ := by
    intro z hz
    have hzN : ‖z‖≤(1/2 : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hHalf hz
    have h := norm_le_norm_sub_add y z
    linarith
  have hPot := (newtonianPotential_eq_of_separated d hd (by norm_num : (0 : ℝ)<1/16)
    (S.codedMeasure ν) S.attractor S.attractor_compact (S.codedMeasure_carried_by_attractor ν) y hsep).2.2
  dsimp only [L,I₀]
  rw [actual_Uw_root,dirichletCutoff_eq_one d (by linarith : 0<R+1) hyHi,one_mul,hPot]

end HarmonicMeasure.Annular

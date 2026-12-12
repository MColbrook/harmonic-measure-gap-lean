module

public import BrownianFarField
public import BrownianObstacleMonotonicity
public import BrownianKilledComparison

@[expose] public section


/-! An actual additive error from killing at a distant sphere. The outer bound
is derived from the genuine far-field estimate; no killed-hit lower premise is
assumed. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric
open scoped ENNReal

theorem exists_uniform_local_obstacle_error (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Set (Ambient d)) (hK : IsCompact K),
      K ⊆ closedBall (0 : Ambient d) (1 / 2) →
      ∀ (E : Set (Ambient d)) (hE : IsCompact E), K ⊆ E →
      ∀ (S : ℝ), 4 < S → E ∩ ball (0 : Ambient d) S ⊆ K →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
      ∀ (x : Ambient d), 1 / 2 < ‖x‖ → ‖x‖ < S →
        hittingProbability d Kᶜ hK.isClosed.isOpen_compl A x -
          C * (newtonianSphereLevel d S * canonicalCapacitaryMeasure d hd K hK A).toReal ≤
            hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ∧
        hittingProbability d Eᶜ hE.isClosed.isOpen_compl A x ≤
          hittingProbability d Kᶜ hK.isClosed.isOpen_compl A x := by
  obtain ⟨B, hB, hfar⟩ := exists_uniform_hitting_far_field_estimate d hd
  refine ⟨1 + B, by linarith, ?_⟩
  intro K hK hHalf E hE hKE S hS hLocal A hA hAK x hxlo hxhi
  let V := ball (0 : Ambient d) S
  let D := V ∩ Kᶜ
  let M := (1 + B) * (newtonianSphereLevel d S * canonicalCapacitaryMeasure d hd K hK A).toReal
  have hMp : 0 ≤ M := mul_nonneg (by linarith) ENNReal.toReal_nonneg
  have hD : IsOpen D := isOpen_ball.inter hK.isClosed.isOpen_compl
  have hxD : x ∈ D := by
    refine ⟨mem_ball_zero_iff.mpr hxhi, ?_⟩
    intro hxK
    exact (not_le_of_gt hxlo) (mem_closedBall_zero_iff.mp (hHalf hxK))
  have hDK : D ⊆ Kᶜ := inter_subset_right
  have hDE : D ⊆ Eᶜ := fun z hz hzE => hz.2 (hLocal ⟨hzE, hz.1⟩)
  have hOuter : ∀ z ∈ frontier V,
      brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl z A ≤ ENNReal.ofReal M := by
    intro z hz
    have hn : ‖z‖ = S := by
      simpa only [dist_zero_right] using mem_sphere.mp (frontier_ball_subset_sphere hz)
    have hb := (abs_le.mp (hfar K hK hHalf A hA S hS z hn)).2
    have hBS : B / S ≤ B := div_le_self (by linarith) (by linarith)
    have hReal : hittingProbability d Kᶜ hK.isClosed.isOpen_compl A z ≤ M := by
      dsimp [M]
      nlinarith [ENNReal.toReal_nonneg (a := newtonianSphereLevel d S * canonicalCapacitaryMeasure d hd K hK A)]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simpa only [hittingProbability, Measure.real_def, ENNReal.toReal_ofReal hMp] using hReal
  have hComp := (brownianExitLaw_killed_comparison d Kᶜ V K
    hK.isClosed.isOpen_compl isOpen_ball hK.isClosed (by intro z hz; simpa using hz)
    hDK x hxD (brownian_exit_ae_finite_of_subset_ball d (by omega) D 0 (by linarith : 0 < S)
      inter_subset_left x) A hA hAK (ENNReal.ofReal M) hOuter).2
  have hdt : brownianExitLaw d D hD x A ≠ ⊤ := measure_ne_top _ _
  have hot : brownianExitLaw d D hD x Vᶜ ≠ ⊤ := measure_ne_top _ _
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨hdt, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hot⟩) hComp
  rw [ENNReal.toReal_add hdt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hot),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hMp] at hR
  have hOut : (brownianExitLaw d D hD x Vᶜ).toReal ≤ 1 := by
    apply ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
    exact (measure_mono (subset_univ _)).trans (brownianExitLaw_mass_le_one d D hD x)
  have hAE : A ⊆ E := hAK.trans hKE
  have hlow := ENNReal.toReal_mono (measure_ne_top _ _)
    (brownianExitLaw_target_mono_of_subset d Eᶜ D hE.isClosed.isOpen_compl hD hDE A hA
      (by intro z hz; simpa only [compl_compl] using hAE hz) x)
  have hupp := ENNReal.toReal_mono (measure_ne_top _ _)
    (brownianExitLaw_target_mono_of_subset d Kᶜ Eᶜ hK.isClosed.isOpen_compl hE.isClosed.isOpen_compl
      (compl_subset_compl.mpr hKE) A hA (by simpa only [compl_compl] using hAK) x)
  constructor
  · change (brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x A).toReal - M ≤ _
    change (brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x A).toReal ≤
      (brownianExitLaw d D hD x A).toReal + M * (brownianExitLaw d D hD x Vᶜ).toReal at hR
    change (brownianExitLaw d D hD x A).toReal ≤
      (brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A).toReal at hlow
    change _ ≤ (brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A).toReal
    nlinarith
  · exact hupp

end HarmonicMeasure.Heat

module

public import SmoothObstacleClip

@[expose] public section


/-!
# Actual energy control of smooth obstacle-preserving clips

The literal classical gradients converge pointwise through the already
proved eventual slope identity. A genuine integrable squared-gradient
majorant gives convergence of actual Dirichlet integrals by dominated
convergence. The smooth obstacle condition is preserved throughout.
-/

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem integrable_sq_gradient_of_smooth_compact {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => ‖gradient φ x‖ ^ 2) := by
  have hg := BMCompactCapacityV2.gradient_smooth_compactSupport_memLp
    (ENNReal.ofReal (2 : ℝ)) hφ hcφ
  simpa only [Real.rpow_two] using
    integrable_norm_rpow_of_memLp (by norm_num : 1 < (2 : ℝ)) hg

def clippedGradientEnergy {d : ℕ} (φ : FluxSpace d → ℝ) (x : FluxSpace d) : ℝ :=
  if 0 < φ x ∧ φ x ≤ 1 then ‖gradient φ x‖ ^ 2 else 0

theorem clippedGradientEnergy_nonneg {d : ℕ} (φ : FluxSpace d → ℝ) (x : FluxSpace d) :
    0 ≤ clippedGradientEnergy φ x := by
  unfold clippedGradientEnergy
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

theorem clippedGradientEnergy_le {d : ℕ} (φ : FluxSpace d → ℝ) (x : FluxSpace d) :
    clippedGradientEnergy φ x ≤ ‖gradient φ x‖ ^ 2 := by
  unfold clippedGradientEnergy
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem integrable_clippedGradientEnergy {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (clippedGradientEnergy φ) := by
  have hs : MeasurableSet {x | 0 < φ x ∧ φ x ≤ 1} :=
    (measurableSet_lt measurable_const hφ.continuous.measurable).inter
      (measurableSet_le hφ.continuous.measurable measurable_const)
  have he : ({x | 0 < φ x ∧ φ x ≤ 1}.indicator (fun x => ‖gradient φ x‖ ^ 2)) =
      clippedGradientEnergy φ := by
    funext x
    by_cases hx : 0 < φ x ∧ φ x ≤ 1 <;> simp [clippedGradientEnergy, hx]
  rw [← he]
  exact (integrable_sq_gradient_of_smooth_compact hφ hcφ).indicator hs

theorem integral_clippedGradientEnergy_le {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    (∫ x, clippedGradientEnergy φ x) ≤ ∫ x, ‖gradient φ x‖ ^ 2 :=
  integral_mono (integrable_clippedGradientEnergy hφ hcφ)
    (integrable_sq_gradient_of_smooth_compact hφ hcφ) (clippedGradientEnergy_le φ)

/-- This is convergence of actual energy integrals, not a supplied energy
inequality for an abstract clip operator. -/
theorem tendsto_integral_sq_gradient_smoothObstacleClip {d : ℕ} {φ : FluxSpace d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Tendsto (fun j : ℕ => ∫ x, ‖gradient (fun y => smoothObstacleClip j (φ y)) x‖ ^ 2)
      atTop (𝓝 (∫ x, clippedGradientEnergy φ x)) := by
  obtain ⟨C, hC, hbound⟩ := smoothObstacleClipSlope_uniform_bound
  have hC0 : 0 ≤ 2 * C := by linarith
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hgi := integrable_sq_gradient_of_smooth_compact hφ hcφ
  apply tendsto_integral_of_dominated_convergence
    (fun x => (2 * C) ^ 2 * ‖gradient φ x‖ ^ 2)
  · intro j
    exact ((BMCompactCapacityV2.continuous_gradient_of_contDiff
      ((smoothObstacleClip_contDiff j).comp hφ)).norm.pow 2).aestronglyMeasurable
  · exact hgi.const_mul ((2 * C) ^ 2)
  · intro j
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _), gradient_smoothObstacleClip_comp hφd, norm_smul]
      have hh := mul_le_mul_of_nonneg_right (hbound j (φ x)) (norm_nonneg (gradient φ x))
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hh 2)
  · exact Eventually.of_forall (fun x => by
      apply tendsto_const_nhds.congr'
      filter_upwards [smoothObstacleClipSlope_eventually_eq (φ x)] with j hj
      rw [gradient_smoothObstacleClip_comp hφd, hj]
      dsimp [clippedGradientEnergy]
      split_ifs <;> simp)

/-- An arbitrary genuine smooth obstacle competitor has genuine smooth
competitors uniformly almost in [0,1] and with arbitrarily small extra energy.
The obstacle set may be thin; admissibility holds pointwise on it. -/
theorem exists_bounded_smooth_obstacle_competitor {d : ℕ} {K : Set (FluxSpace d)}
    {φ : FluxSpace d → ℝ} (hφ : BMCompactCapacityV2.Admissible K univ φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : FluxSpace d → ℝ, BMCompactCapacityV2.Admissible K univ ψ ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 + ε) ∧
      (∫ x, ‖gradient ψ x‖ ^ 2) ≤ (∫ x, ‖gradient φ x‖ ^ 2) + ε := by
  have hE := tendsto_integral_sq_gradient_smoothObstacleClip hφ.1 hφ.2.1
  have hElim := integral_clippedGradientEnergy_le hφ.1 hφ.2.1
  have hEevent : ∀ᶠ j : ℕ in atTop,
      (∫ x, ‖gradient (fun y => smoothObstacleClip j (φ y)) x‖ ^ 2) <
        (∫ x, clippedGradientEnergy φ x) + ε :=
    hE.eventually (eventually_lt_nhds (lt_add_of_pos_right _ hε))
  have hn : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hδ : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hδevent := hδ.eventually (eventually_lt_nhds hε)
  obtain ⟨j, hjE, hjδ⟩ := (hEevent.and hδevent).exists
  refine ⟨fun x => smoothObstacleClip j (φ x), admissible_smoothObstacleClip hφ j, ?_, ?_⟩
  · intro x
    have hb := smoothObstacleClip_bounds j (φ x)
    exact ⟨hb.1, by linarith [hb.2]⟩
  · exact hjE.le.trans (add_le_add hElim le_rfl)

end HarmonicMeasure.Potential


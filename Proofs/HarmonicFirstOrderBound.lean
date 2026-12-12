module

public import PuncturedHarmonicDerivative
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-! Dimensional first-order control from the genuine harmonic interior derivative
estimate. Reuses the attributed Apache-2 Elliptic coordinate estimate and
Mathlib's convex mean-value theorem; no derivative bound is assumed. -/

set_option autoImplicit false
namespace HarmonicMeasure.Potential
open PDE Set

/-- One dimensional constant, selected before every harmonic function and its
actual uniform absolute bound. -/
theorem exists_harmonic_first_order_constant (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ (⊤ : ℕ∞) f (euclideanBall 0 (1 / 2 : ℝ)) →
      (∀ y ∈ euclideanBall 0 (1 / 2 : ℝ), euclideanCoordLaplacian f y = 0) →
      (∀ y ∈ euclideanBall 0 (1 / 2 : ℝ), |f y| ≤ M) →
      ∀ x ∈ euclideanBall 0 (1 / 4 : ℝ), |f x - f 0| ≤ C * M * vecEuclideanNorm x := by
  let C := 8 * (d : ℝ) * (|harmonicKernelDerivConst d| + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro f M hM hf hΔ hbound
  let B := 8 * (|harmonicKernelDerivConst d| + 1) * M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsmall : euclideanBall (0 : Vec d) (1 / 4 : ℝ) ⊆ euclideanBall 0 (1 / 2 : ℝ) :=
    euclideanBall_mono (by norm_num) (by norm_num)
  have hcoord : ∀ y ∈ euclideanBall (0 : Vec d) (1 / 4 : ℝ), ∀ i : Fin d,
      |euclideanCoordDeriv i f y| ≤ B := by
    intro y hy i
    have hny : vecEuclideanNorm y < 1 / 4 := by
      simpa only [sub_zero] using (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 4)).mp hy
    have hsub : euclideanBall y (1 / 4 : ℝ) ⊆ euclideanBall 0 (1 / 2 : ℝ) := by
      intro z hz
      have hnz := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 4)).mp hz
      have hn : vecEuclideanNorm z ≤ vecEuclideanNorm (z - y) + vecEuclideanNorm y := by
        calc
          vecEuclideanNorm z = vecEuclideanNorm ((z - y) + y) := by congr 1; abel
          _ ≤ _ := vecEuclideanNorm_add_le _ _
      apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      simpa only [sub_zero] using (show vecEuclideanNorm z < 1 / 2 by linarith)
    have hb := abs_euclideanCoordDeriv_le_of_harmonicOn hd (hf.mono hsub)
      (fun z hz => hΔ z (hsub hz)) (by norm_num : (0 : ℝ) < 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1 / 4)
      (fun z hz => hbound z (hsub (euclideanBall_mono (by norm_num) (by norm_num) hz))) i
    calc
      |euclideanCoordDeriv i f y| ≤ harmonicKernelDerivConst d / (1 / 8) * M := hb
      _ ≤ B := by dsimp [B]; nlinarith [le_abs_self (harmonicKernelDerivConst d)]
  have hdiff : ∀ y ∈ euclideanBall (0 : Vec d) (1 / 4 : ℝ), DifferentiableAt ℝ f y := by
    intro y hy
    exact (hf.contDiffAt ((isOpen_euclideanBall _ _).mem_nhds (hsmall hy))).differentiableAt (by simp)
  have hop : ∀ y ∈ euclideanBall (0 : Vec d) (1 / 4 : ℝ), ‖fderiv ℝ f y‖ ≤ (d : ℝ) * B := by
    intro y hy
    apply ContinuousLinearMap.opNorm_le_bound (fderiv ℝ f y) (by positivity)
    intro z
    rw [fderiv_apply_eq_vecDot_classicalGradient, vecDot]
    calc
      ‖∑ i : Fin d, classicalGradient f y i * z i‖ ≤
          ∑ i : Fin d, ‖classicalGradient f y i * z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, B * ‖z‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hcoord y hy i) (norm_le_pi_norm z i) (norm_nonneg _) hB
      _ = (d : ℝ) * B * ‖z‖ := by simp [mul_assoc]
  intro x hx
  have h0 := center_mem_euclideanBall (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 4)
  have hb := (convex_euclideanBall (0 : Vec d) (1 / 4 : ℝ)).norm_image_sub_le_of_norm_fderiv_le hdiff hop h0 hx
  calc
    |f x - f 0| ≤ (d : ℝ) * B * ‖x - 0‖ := hb
    _ ≤ (d : ℝ) * B * vecEuclideanNorm x := by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (norm_le_vecEuclideanNorm x) (by positivity)
    _ = C * M * vecEuclideanNorm x := by dsimp [C, B]; ring

end HarmonicMeasure.Potential

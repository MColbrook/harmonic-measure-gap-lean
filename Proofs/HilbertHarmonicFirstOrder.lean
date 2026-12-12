module

public import HarmonicFirstOrderBound
public import LocalHilbertLaplacian

@[expose] public section


set_option autoImplicit false
namespace HarmonicMeasure.Potential
open PDE PDE.Internal Set Metric
open scoped Laplacian

/-- The dimensional first-order estimate on the actual Hilbert Euclidean space. -/
theorem exists_hilbert_harmonic_first_order_constant (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : HilbertVec d → ℝ) (M : ℝ), 0 ≤ M →
      ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 (1 / 2 : ℝ)) →
      (∀ y ∈ ball 0 (1 / 2 : ℝ), Δ f y = 0) →
      (∀ y ∈ ball 0 (1 / 2 : ℝ), |f y| ≤ M) →
      ∀ x ∈ ball 0 (1 / 4 : ℝ), |f x - f 0| ≤ C * M * ‖x‖ := by
  obtain ⟨C, hC, h⟩ := exists_harmonic_first_order_constant d hd
  refine ⟨C, hC, ?_⟩
  intro f M hM hf hΔ hbound x hx
  have hpre (R : ℝ) (hR : 0 < R) :
      (toHilbert : Vec d → HilbertVec d) ⁻¹' ball 0 R = euclideanBall 0 R := by
    simpa only [map_zero] using preimage_ball_toHilbert (0 : Vec d) hR
  have hmaps : MapsTo (toHilbert : Vec d → HilbertVec d)
      (euclideanBall 0 (1 / 2 : ℝ)) (ball 0 (1 / 2 : ℝ)) := by
    intro y hy
    change y ∈ (toHilbert : Vec d → HilbertVec d) ⁻¹' ball 0 (1 / 2 : ℝ)
    rwa [hpre (1 / 2) (by norm_num)]
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ toHilbert) (euclideanBall 0 (1 / 2 : ℝ)) :=
    hf.comp toHilbert.contDiff.contDiffOn hmaps
  have hΔF : ∀ y ∈ euclideanBall (0 : Vec d) (1 / 2 : ℝ),
      euclideanCoordLaplacian (f ∘ toHilbert) y = 0 := by
    intro y hy
    rw [native_laplacian_comp_toHilbert_at d f y
      ((hf.contDiffAt (isOpen_ball.mem_nhds (hmaps hy))).of_le (by simp))]
    exact hΔ _ (hmaps hy)
  have hxN : toHilbert.symm x ∈ euclideanBall 0 (1 / 4 : ℝ) := by
    rw [← hpre (1 / 4) (by norm_num)]
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hx
  have hb := h (f ∘ toHilbert) M hM hF hΔF (fun y hy => hbound _ (hmaps hy))
    (toHilbert.symm x) hxN
  simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply, map_zero,
    Vec.vecEuclideanNorm_eq_norm_toHilbertVec, ← toHilbert_apply] using hb

end HarmonicMeasure.Potential

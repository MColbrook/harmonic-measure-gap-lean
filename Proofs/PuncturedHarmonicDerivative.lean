module

public import PDEFoundation.PDE.HarmonicDerivativeBounds

@[expose] public section


/-! Native-coordinate estimate for an actual bounded punctured-ball harmonic
function. The interior estimate is reused from the attributed Apache-2 Elliptic
port, exact commit 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. -/

set_option autoImplicit false

namespace HarmonicMeasure.Potential
open PDE Set

/-- The actual first coordinate derivative has the integrable inverse-radius
majorant needed for isolated-point removal in dimension at least three. -/
theorem punctured_harmonic_coord_derivative_bound
    (d : ℕ) (hd : 0 < d) (f : Vec d → ℝ) (M : ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (euclideanBall 0 1 \ {0}))
    (hΔ : ∀ x ∈ euclideanBall 0 1 \ {0}, euclideanCoordLaplacian f x = 0)
    (hM : ∀ x ∈ euclideanBall 0 1 \ {0}, |f x| ≤ M)
    (x : Vec d) (hx : x ∈ euclideanBall 0 (1 / 2 : ℝ)) (hx0 : x ≠ 0)
    (i : Fin d) :
    |euclideanCoordDeriv i f x| ≤
      (4 * harmonicKernelDerivConst d * M) / vecEuclideanNorm x := by
  have hn : 0 < vecEuclideanNorm x := vecEuclideanNorm_pos_iff.mpr hx0
  have hnx : vecEuclideanNorm x < 1 / 2 := by
    simpa only [sub_zero] using
      (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1 / 2)).mp hx
  have hsub : euclideanBall x (vecEuclideanNorm x / 2) ⊆ euclideanBall 0 1 \ {0} := by
    intro z hz
    have hzx := (mem_euclideanBall_iff_vecEuclideanNorm_lt (by positivity : 0 < vecEuclideanNorm x / 2)).mp hz
    have hnz : vecEuclideanNorm z ≤ vecEuclideanNorm (z - x) + vecEuclideanNorm x := by
      calc
        vecEuclideanNorm z = vecEuclideanNorm ((z - x) + x) := by congr 1; abel
        _ ≤ _ := vecEuclideanNorm_add_le _ _
    refine ⟨?_, ?_⟩
    · apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ) < 1)).mpr
      simpa only [sub_zero] using (show vecEuclideanNorm z < 1 by linarith)
    · simp only [mem_singleton_iff]
      intro hz0
      subst z
      rw [vecEuclideanNorm_sub_comm, sub_zero] at hzx
      linarith
  have hb := abs_euclideanCoordDeriv_le_of_harmonicOn hd (hf.mono hsub)
    (fun z hz => hΔ z (hsub hz))
    (show 0 < vecEuclideanNorm x / 4 by positivity)
    (show vecEuclideanNorm x / 4 < vecEuclideanNorm x / 2 by linarith)
    (fun z hz => hM z (hsub (euclideanBall_mono (by positivity : 0 ≤ vecEuclideanNorm x / 4) (by linarith : vecEuclideanNorm x / 4 ≤ vecEuclideanNorm x / 2) hz))) i
  convert hb using 1; ring

end HarmonicMeasure.Potential

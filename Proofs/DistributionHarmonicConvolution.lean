module

public import PDEFoundation.PDE.HarmonicConvolution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section


/-!
# Compact smoothing of an actual locally integrable distributional solution

The weak equation here is the literal integral against the coordinate
Laplacian of every smooth compact test. Local integrability proves those
pairings integrable.  No H1 membership or harmonic representative is assumed.
The convolution calculus is reused, with Apache-2.0 attribution, from the
private pinned EllipticRegularityLean port; it is independently kernel checked.
-/

noncomputable section
open MeasureTheory Set
open scoped Convolution

namespace HarmonicMeasure.Potential

theorem integrable_distribution_laplacian_pairing {d : ℕ} {f : PDE.Vec d → ℝ}
    (hf : LocallyIntegrable f) {φ : PDE.Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun x => f x * PDE.euclideanCoordLaplacian φ x) := by
  have hcont : Continuous (PDE.euclideanCoordLaplacian φ) := by
    unfold PDE.euclideanCoordLaplacian
    exact continuous_finsetSum _ (fun i _ =>
      (PDE.contDiff_euclideanCoordSecondDeriv hφ i i).continuous)
  have hc : HasCompactSupport (PDE.euclideanCoordLaplacian φ) := by
    classical
    have hs : HasCompactSupport (∑ i : Fin d, PDE.euclideanCoordSecondDeriv i i φ) :=
      HasCompactSupport.finset_sum (fun i _ =>
        PDE.hasCompactSupport_euclideanCoordSecondDeriv hcφ i i)
    have he : PDE.euclideanCoordLaplacian φ = ∑ i : Fin d, PDE.euclideanCoordSecondDeriv i i φ := by
      funext x
      simp only [Finset.sum_apply, PDE.euclideanCoordLaplacian]
    rw [he]
    exact hs
  exact hf.integrable_smul_right_of_hasCompactSupport hcont hc

/-- Compact smooth convolution turns the literal L1 distributional equation
into a genuine globally smooth classically harmonic function. -/
theorem contDiff_harmonic_convolution_of_distributional {d : ℕ} {f : PDE.Vec d → ℝ}
    (hf : LocallyIntegrable f)
    (hweak : ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, f x * PDE.euclideanCoordLaplacian φ x) = 0)
    {K : PDE.Vec d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hcK : HasCompactSupport K) :
    ContDiff ℝ (⊤ : ℕ∞) (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) ∧
      ∀ a, PDE.euclideanCoordLaplacian
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) a = 0 := by
  refine ⟨HasCompactSupport.contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ) hcK hK hf, ?_⟩
  intro a
  let ψ : PDE.Vec d → ℝ := fun y => K (a - y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hcψ : HasCompactSupport ψ := by
    exact hcK.comp_homeomorph (Homeomorph.subLeft a)
  calc
    PDE.euclideanCoordLaplacian
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) a =
        (PDE.euclideanCoordLaplacian K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) a :=
      congrFun (PDE.euclideanCoordLaplacian_convolution_left hcK hK hf) a
    _ = ∫ y, f y * PDE.euclideanCoordLaplacian K (a - y) := by
      rw [convolution_eq_swap]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_comm]
    _ = ∫ y, f y * PDE.euclideanCoordLaplacian ψ y := by
      apply integral_congr_ae
      filter_upwards with y
      rw [PDE.euclideanCoordLaplacian_comp_const_sub hK a y]
    _ = 0 := hweak ψ hψ hcψ

end HarmonicMeasure.Potential


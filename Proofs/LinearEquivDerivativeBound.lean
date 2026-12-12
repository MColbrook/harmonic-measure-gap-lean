module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

@[expose] public section


/-! Exact norm control of actual iterated derivatives under an arbitrary
continuous linear equivalence. No isometry between the native and Hilbert
norms is asserted, and the genuine operator-norm factors are retained. -/
noncomputable section
open Filter Set
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem linearEquiv_norm_iteratedFDeriv_comp_le (e : G ≃L[ℝ] E) (f : E → F)
    (n : ℕ) (x : G) :
    ‖iteratedFDeriv ℝ n (f ∘ e) x‖≤
      ‖iteratedFDeriv ℝ n f (e x)‖*‖e.toContinuousLinearMap‖^n := by
  have he := e.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (mem_univ (e x)) n
  simp only [preimage_univ,iteratedFDerivWithin_univ] at he
  rw [he]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ n f (e x)).norm_compContinuousLinearMap_le
      (fun _ : Fin n => e.toContinuousLinearMap)

theorem linearEquiv_norm_iteratedFDeriv_three_bound (e : G ≃L[ℝ] E) (f : E → F)
    (x : G) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n f (e x)‖≤C) (n : ℕ) (hn : n≤3) :
    ‖iteratedFDeriv ℝ n (f ∘ e) x‖≤C*(1+‖e.toContinuousLinearMap‖)^3 := by
  have hpow : ‖e.toContinuousLinearMap‖^n≤(1+‖e.toContinuousLinearMap‖)^3 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) n).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg e.toContinuousLinearMap]) hn)
  exact (linearEquiv_norm_iteratedFDeriv_comp_le e f n x).trans
    (mul_le_mul (hbound n hn) hpow (pow_nonneg (norm_nonneg _) _) hC)

end HarmonicMeasure.Annular

module

public import PuncturedHarmonicLp
public import PDEFoundation.Analysis.ClassicalDivergencePointRemoval
public import PDEFoundation.PDE.HarmonicWeylRepresentative
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section


/-! Removal of a bounded isolated harmonic singularity, with all L2 and weak
identities derived. The point-removal and Weyl proofs are reused from the
attributed Apache-2 Elliptic port at commit
1e29da02bcc6e3c2359a5b8e0559e76d02ec4002. -/

set_option autoImplicit false
namespace HarmonicMeasure.Potential
open PDE MeasureTheory Set

/-- A genuinely bounded smooth harmonic function on the punctured unit ball has
an actual smooth harmonic extension on the half ball in dimension at least
three. No H1 membership or weak-equation premise is supplied by the caller. -/
theorem exists_bounded_punctured_harmonic_extension
    (d : ℕ) (hd : 3 ≤ d) (f : Vec d → ℝ) (M : ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (euclideanBall 0 1 \ {0}))
    (hΔ : ∀ x ∈ euclideanBall 0 1 \ {0}, euclideanCoordLaplacian f x = 0)
    (hM : ∀ x ∈ euclideanBall 0 1 \ {0}, |f x| ≤ M) :
    ∃ v : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 (1 / 2 : ℝ)) ∧
      (∀ x ∈ euclideanBall 0 (1 / 2 : ℝ), euclideanCoordLaplacian v x = 0) ∧
      EqOn v f (euclideanBall 0 (1 / 2 : ℝ) \ {0}) := by
  let : NeZero d := ⟨by omega⟩
  let U := euclideanBall (0 : Vec d) (1 / 2 : ℝ)
  let G : Vec d → Vec d := fun x i => euclideanCoordDeriv i f x
  have hU : IsOpen U := isOpen_euclideanBall _ _
  have hP : IsOpen (U \ {(0 : Vec d)}) := hU.sdiff isClosed_singleton
  have hsub : U \ {(0 : Vec d)} ⊆ euclideanBall 0 1 \ {0} := by
    intro x hx
    exact ⟨euclideanBall_mono (by norm_num) (by norm_num) hx.1, hx.2⟩
  obtain ⟨hL2, hG2⟩ := punctured_harmonic_memLp_two d hd f M hf hΔ hM
  have hweakP : HasWeakGradientOn (U \ {(0 : Vec d)}) f G := by
    intro i
    rw [hasWeakPartialDerivOn_iff_forall_testFunction]
    intro φ
    exact integral_mul_weakTestFunction_partialDeriv_eq_neg_integral_fderiv_mul hP
      ((hf.mono hsub).of_le (by simp)) φ i
  have hweak : HasWeakGradientOn U f G :=
    hasWeakGradientOn_of_diff_singleton_zero (by omega) hU hL2 hG2 hweakP
  let u : H1Function U :=
    { toFun := f, grad := G, memL2 := hL2, gradMemL2 := hG2, hasWeakGradient := hweak }
  have hCG : ∀ i, ContDiffOn ℝ 1 (fun x => G x i) (U \ {(0 : Vec d)}) := by
    intro i
    have hh : ContDiffOn ℝ 1 (fderiv ℝ f) (U \ {(0 : Vec d)}) := (hf.mono hsub).fderiv_of_isOpen hP (by simp)
    exact hh.clm_apply contDiffOn_const
  have hdiv : ∀ x ∈ U \ {(0 : Vec d)},
      (∑ i : Fin d, classicalGradient (fun y => G y i) x i) = 0 := by
    intro x hx
    exact hΔ x (hsub hx)
  have hzero := integral_vecDot_grad_eq_zero_of_classical_divergence_punctured
    (by omega : 2 ≤ d) hU G hG2 hCG hdiv
  have hdata : DivergenceFormL2DataOn (fun _ : Vec d => (1 : Mat d)) U u 0 0 := by
    constructor
    · intro i
      simpa [matVecMul, Matrix.one_apply, u, G, U, MemLpOn, volumeOn] using hG2 i
    · exact MemLp.zero
    · intro i
      exact MemLp.zero
  have hsol : IsWeakDivergenceFormSolutionOn (fun _ : Vec d => (1 : Mat d)) U u 0 0 := by
    intro φ
    refine ⟨hdata.testable φ, ?_⟩
    simpa [matVecMul, Matrix.one_apply, u, vecDot] using hzero φ
  obtain ⟨v, hv, hΔv, hAE, _⟩ := exists_harmonicWeylRepresentative
    (by omega : 0 < d) (by norm_num : (0 : ℝ) < 1 / 2) u hsol
  refine ⟨v, hv, hΔv, ?_⟩
  have hAEp : v =ᵐ[volume.restrict (U \ {(0 : Vec d)})] f :=
    ae_restrict_of_ae_restrict_of_subset sdiff_subset hAE
  exact Measure.eqOn_open_of_ae_eq hAEp hP (hv.continuousOn.mono sdiff_subset)
    (hf.mono hsub).continuousOn

end HarmonicMeasure.Potential

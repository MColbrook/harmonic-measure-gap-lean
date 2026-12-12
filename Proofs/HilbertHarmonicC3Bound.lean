module

public import NativeHarmonicC3Bound
public import LinearEquivDerivativeBound
public import AnnularNativeBridge
public import FullJetCompactness

@[expose] public section


/-! Uniform genuine Hilbert-space C3 bounds for the actual harmonic
family, derived by exact native-coordinate transport. Correct operator-norm
factors are retained; the native sup norm is never identified with norm2. -/
noncomputable section
open Filter Set MeasureTheory Metric PDE
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem iterated_derivative_norms_le_of_nested {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x : E) (B : ℝ)
    (h₀ : ‖f x‖≤B) (h₁ : ‖fderiv ℝ f x‖≤B)
    (h₂ : ‖fderiv ℝ (fderiv ℝ f) x‖≤B)
    (h₃ : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖≤B) :
    ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n f x‖≤B := by
  intro n hn
  interval_cases n
  · simpa only [norm_iteratedFDeriv_zero] using h₀
  · simpa only [norm_iteratedFDeriv_one] using h₁
  · rw [show (2 : ℕ)=1+1 by rfl,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    exact h₂
  · rw [show (3 : ℕ)=2+1 by rfl,←norm_iteratedFDeriv_fderiv,
      show (2 : ℕ)=1+1 by rfl,←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    exact h₃

theorem hilbert_harmonic_uniform_C3_bound (d : ℕ) (hd : 0<d) (M : ℝ) (hM : 0≤M) :
    ∃ C : ℝ,0<C ∧ ∀ H : Euclidean d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) H (ball 0 2) →
      (∀ z∈ball (0 : Euclidean d) 2,Δ H z=0) →
      (∀ z∈closedBall (0 : Euclidean d) (3/2),|H z|≤M) →
      ∀ x∈closedBall (0 : Euclidean d) (11/8),∀ n : ℕ,n≤3 →
        ‖iteratedFDeriv ℝ n H x‖≤C := by
  obtain ⟨B,hB,hNative⟩ := native_harmonic_uniform_nested_C3_bound d hd M hM
  let e : Vec d ≃L[ℝ] Euclidean d := PDE.Internal.toHilbert
  let C : ℝ := B*(1+‖e.symm.toContinuousLinearMap‖)^3
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro H hH hharm hVal x hx n hn
  let v : Vec d → ℝ := H ∘ e
  have hBall : (e : Vec d → Euclidean d) ⁻¹' ball 0 2=euclideanBall 0 2 := by
    simpa only [map_zero] using PDE.Internal.preimage_ball_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)<2)
  have hMaps : MapsTo (e : Vec d → Euclidean d) (euclideanBall 0 2) (ball 0 2) := by
    intro y hy
    change y∈(e : Vec d → Euclidean d) ⁻¹' ball 0 2
    rwa [hBall]
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) v (euclideanBall 0 2) :=
    hH.comp e.contDiff.contDiffOn hMaps
  have hh (y : Vec d) (hy : y∈euclideanBall (0 : Vec d) 2) : euclideanCoordLaplacian v y=0 := by
    change euclideanCoordLaplacian (fun z => H (PDE.Internal.toHilbert z)) y=0
    rw [native_laplacian_eq_hilbert_at H y
      (((hH _ (hMaps hy)).contDiffAt (isOpen_ball.mem_nhds (hMaps hy))).of_le (by norm_num))]
    exact hharm _ (hMaps hy)
  have hvM (y : Vec d) (hy : y∈euclideanClosedBall (0 : Vec d) (3/2)) : |v y|≤M := by
    have he := PDE.Internal.preimage_closedBall_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)≤3/2)
    have hye : e y∈closedBall (0 : Euclidean d) (3/2) := by
      change y∈(e : Vec d → Euclidean d) ⁻¹' closedBall 0 (3/2)
      simpa only [map_zero] using (he.symm ▸ hy)
    exact hVal _ hye
  have hxN : e.symm x∈euclideanClosedBall (0 : Vec d) (11/8) := by
    rw [←PDE.Internal.preimage_closedBall_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ)≤11/8)]
    change e (e.symm x)∈closedBall (e 0) (11/8)
    simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hNative v hv hh hvM (e.symm x) hxN
  have hN := iterated_derivative_norms_le_of_nested v (e.symm x) B h₀ h₁ h₂ h₃
  have h := linearEquiv_norm_iteratedFDeriv_three_bound e.symm v x B hB.le hN n hn
  have heq : v ∘ e.symm=H := by
    funext y
    simp only [Function.comp_def,v,ContinuousLinearEquiv.apply_symm_apply]
  rwa [heq] at h

end HarmonicMeasure.Annular

module

public import PuncturedHarmonicRemoval
public import LocalHilbertLaplacian
public import Mathlib.Topology.Order.Lattice

@[expose] public section


/-! Actual bounded harmonic removability on the Hilbert Euclidean carrier,
transported through the exact volume and differential dictionaries. -/

set_option autoImplicit false
namespace HarmonicMeasure.Potential
open PDE PDE.Internal MeasureTheory Set Metric
open scoped Laplacian

/-- A continuous real function on an open native domain inherits an almost
 everywhere absolute bound pointwise, using the full support of actual volume. -/
theorem continuousOn_abs_bound_of_ae (d : ℕ) {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContinuousOn f U) (M : ℝ)
    (hM : ∀ᵐ x ∂volume.restrict U, |f x| ≤ M) : ∀ x ∈ U, |f x| ≤ M := by
  have heq : (fun x => min |f x| M) =ᵐ[volume.restrict U] (fun x => |f x|) :=
    hM.mono (fun _ hx => min_eq_left hx)
  have heqOn := Measure.eqOn_open_of_ae_eq heq hU
    (hf.norm.inf continuousOn_const) hf.norm
  intro x hx
  exact min_eq_left_iff.mp (heqOn hx)

/-- Genuine bounded isolated-point removal; all integrability and weak-equation
premises were proved in the native-coordinate theorem. -/
theorem exists_bounded_hilbert_harmonic_extension
    (d : ℕ) (hd : 3 ≤ d) (f : HilbertVec d → ℝ) (M : ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (ball 0 1 \ {0}))
    (hΔ : ∀ x ∈ ball 0 1 \ {0}, Δ f x = 0)
    (hM : ∀ x ∈ ball 0 1 \ {0}, |f x| ≤ M) :
    ∃ v : HilbertVec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 (1 / 2 : ℝ)) ∧
      (∀ x ∈ ball 0 (1 / 2 : ℝ), Δ v x = 0) ∧
      EqOn v f (ball 0 (1 / 2 : ℝ) \ {0}) ∧
      (∀ x ∈ ball 0 (1 / 2 : ℝ), |v x| ≤ M) := by
  let : NeZero d := ⟨by omega⟩
  have hpre (R : ℝ) (hR : 0 < R) :
      (toHilbert : Vec d → HilbertVec d) ⁻¹' ball 0 R = euclideanBall 0 R := by
    simpa only [map_zero] using preimage_ball_toHilbert (0 : Vec d) hR
  have hpre0 : (toHilbert : Vec d → HilbertVec d) ⁻¹' {0} = {0} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    constructor
    · intro hx
      simpa only [map_zero, ContinuousLinearEquiv.symm_apply_apply] using congrArg toHilbert.symm hx
    · rintro rfl
      exact map_zero _
  have hpreP : (toHilbert : Vec d → HilbertVec d) ⁻¹' (ball 0 1 \ {0}) =
      euclideanBall 0 1 \ {0} := by
    rw [preimage_sdiff, hpre 1 (by norm_num), hpre0]
  let F : Vec d → ℝ := f ∘ toHilbert
  have hmaps : MapsTo (toHilbert : Vec d → HilbertVec d)
      (euclideanBall 0 1 \ {0}) (ball 0 1 \ {0}) := by
    intro x hx
    change x ∈ (toHilbert : Vec d → HilbertVec d) ⁻¹' (ball 0 1 \ {0})
    rw [hpreP]
    exact hx
  have hFP : ContDiffOn ℝ (⊤ : ℕ∞) F (euclideanBall 0 1 \ {0}) :=
    hf.comp toHilbert.contDiff.contDiffOn hmaps
  have hΔF : ∀ x ∈ euclideanBall 0 1 \ {0}, euclideanCoordLaplacian F x = 0 := by
    intro x hx
    rw [native_laplacian_comp_toHilbert_at d f x
      ((hf.contDiffAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds (hmaps hx))).of_le (by simp))]
    exact hΔ (toHilbert x) (hmaps hx)
  obtain ⟨V, hV, hΔV, hVF⟩ := exists_bounded_punctured_harmonic_extension d hd F M hFP hΔF
    (fun x hx => hM (toHilbert x) (hmaps hx))
  let v : HilbertVec d → ℝ := V ∘ toHilbert.symm
  have hback : MapsTo (toHilbert.symm : HilbertVec d → Vec d)
      (ball 0 (1 / 2 : ℝ)) (euclideanBall 0 (1 / 2 : ℝ)) := by
    intro x hx
    rw [← hpre (1 / 2) (by norm_num)]
    simpa only [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hx
  have hVsmooth : ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 (1 / 2 : ℝ)) :=
    hV.comp toHilbert.symm.contDiff.contDiffOn hback
  have hVbound : ∀ x ∈ euclideanBall 0 (1 / 2 : ℝ), |V x| ≤ M := by
    apply continuousOn_abs_bound_of_ae d (isOpen_euclideanBall _ _) hV.continuousOn M
    have hne : ∀ᵐ x : Vec d ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_ne_iff] using! (measure_singleton (0 : Vec d))
    filter_upwards [ae_restrict_of_ae hne,
      ae_restrict_mem (isOpen_euclideanBall (0 : Vec d) (1 / 2 : ℝ)).measurableSet] with x hx0 hx
    rw [hVF ⟨hx, hx0⟩]
    apply hM (toHilbert x)
    apply hmaps
    exact ⟨euclideanBall_mono (by norm_num) (by norm_num) hx, hx0⟩
  refine ⟨v, hVsmooth, ?_, ?_, fun x hx => hVbound (toHilbert.symm x) (hback hx)⟩
  · intro x hx
    have hlocal := laplacian_comp_native_toHilbert_symm_at d V (toHilbert.symm x)
      ((hV.contDiffAt ((isOpen_euclideanBall _ _).mem_nhds (hback hx))).of_le (by simp))
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hlocal.trans (hΔV _ (hback hx))
  · intro x hx
    have hx0 : toHilbert.symm x ≠ (0 : Vec d) := by
      intro hzero
      have : x = 0 := by simpa only [map_zero, ContinuousLinearEquiv.apply_symm_apply] using congrArg toHilbert hzero
      exact hx.2 this
    have heq := hVF ⟨hback hx.1, hx0⟩
    simpa only [v, F, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using heq

end HarmonicMeasure.Potential

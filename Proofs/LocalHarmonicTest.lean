module

public import TraceLaplacianDictionary
public import CompactC3Localization
public import CompactLaplacianTest

@[expose] public section


/-! True compact-test weak harmonicity from local classical harmonicity.
A genuine smooth compact localization is constructed; its actual Green identity
is the previously checked compact-test integration-by-parts theorem. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Contact
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem laplacian_eq_of_eventuallyEq (d : ℕ) (f g : Ambient d → ℝ) (x : Ambient d)
    (he : f=ᶠ[𝓝 x]g) : Δ f x=Δ g x := by
  have hD := (he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)) x,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin d) ℝ)) x,hD]

theorem laplacian_zero_outside_tsupport (d : ℕ) (f : Ambient d → ℝ) (x : Ambient d)
    (hx : x∉tsupport f) : Δ f x=0 := by
  have he : f=ᶠ[𝓝 x](fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hx
  simpa only [laplacian_const,Pi.zero_apply] using laplacian_eq_of_eventuallyEq d f (fun _ => 0) x he

theorem integral_harmonic_mul_laplacian_zero (d : ℕ) (H φ : Ambient d → ℝ)
    (V : Set (Ambient d)) (hV : IsOpen V)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H V) (hLap : ∀ x∈V,Δ H x=0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hSupp : tsupport φ⊆V) :
    Integrable (fun x => H x*Δ φ x) ∧ (∫ x,H x*Δ φ x)=0 := by
  obtain ⟨U,hU,hAU,hUV,hUc⟩ := exists_open_between_and_isCompact_closure hcφ.isCompact hV hSupp
  obtain ⟨χ,hχ,_hRange,_hCχ,hSχ,r,hr,hEqχ⟩ :=
    compact_core_smooth_cutoff (tsupport φ) U hcφ.isCompact hU hAU hUc
  let L : Ambient d → ℝ := fun x => χ x*H x
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    smooth_localization_contDiff χ H hχ V hV (hSχ.trans hUV) hH
  have hEq (x : Ambient d) (hx : x∈tsupport φ) : L=ᶠ[𝓝 x]H := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    have hxy : ‖x-y‖<r := by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    dsimp only [L]
    rw [hEqχ x hx y hxy,one_mul]
  have hGreen := compact_hessianTrace_self_adjoint d L φ hL hφ hcφ
  have hProd (x : Ambient d) : H x*Δ φ x=L x*hessianTrace φ x := by
    rw [hessianTrace_eq_mathlib_laplacian d φ x (hφ.contDiffAt.of_le (by norm_num))]
    by_cases hx : x∈tsupport φ
    · rw [(hEq x hx).eq_of_nhds]
    · rw [laplacian_zero_outside_tsupport d φ x hx,mul_zero,mul_zero]
  have hZero (x : Ambient d) : φ x*hessianTrace L x=0 := by
    by_cases hx : φ x=0
    · rw [hx,zero_mul]
    · have hxS : x∈tsupport φ := subset_closure hx
      rw [hessianTrace_eq_mathlib_laplacian d L x (hL.contDiffAt.of_le (by norm_num)),
        laplacian_eq_of_eventuallyEq d L H x (hEq x hxS),hLap x (hSupp hxS),mul_zero]
  refine ⟨hGreen.2.1.congr (ae_of_all _ fun x => (hProd x).symm),?_⟩
  calc
    (∫ x,H x*Δ φ x)=(∫ x,L x*hessianTrace φ x) := integral_congr_ae (ae_of_all _ hProd)
    _=∫ x,φ x*hessianTrace L x := hGreen.2.2.symm
    _=0 := by simp only [hZero,integral_zero]

end HarmonicMeasure.Annular

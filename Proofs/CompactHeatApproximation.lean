module

public import CompactInputHeatJets
public import HeatGaussianMarkTransport
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section


/-! A genuine uniform C2 approximate identity for smooth compact inputs.
The error is bounded by the actual first heat-kernel moment and a derived
Lipschitz constant from the next true derivative. -/
noncomputable section
open Filter MeasureTheory Metric Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem vectorHeat_lipschitz_error (d : ℕ) (f : Ambient d → F) (hf : Continuous f)
    (hComp : HasCompactSupport f) (L : ℝ) (hL : 0≤L)
    (hLip : ∀ a b,‖f a-f b‖≤L*‖a-b‖) (ρ : ℝ) (hρ : 0<ρ) (x : Ambient d) :
    ‖vectorHeatConvolution d f (ρ^2) x-f x‖≤
      L*(Real.sqrt 2*ρ)*(∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d) := by
  have ht : 0<ρ^2 := sq_pos_of_pos hρ
  have hi := vectorHeat_integrable_compact d f hf hComp (ρ^2) ht x
  have hc : Integrable (fun z : Ambient d => Heat.kernel d (ρ^2) z • f x) :=
    (Heat.kernel_integrable d ht).smul_const (f x)
  have hec : (∫ z : Ambient d,Heat.kernel d (ρ^2) z • f x)=f x := by
    rw [integral_smul_const,Heat.kernel_integral d ht,one_smul]
  have hig : Integrable (fun z : Ambient d => Heat.kernel d (ρ^2) z • (f (x-z)-f x)) :=
    (hi.sub hc).congr (ae_of_all _ fun z => by simp only [Pi.sub_apply,smul_sub])
  have heq : vectorHeatConvolution d f (ρ^2) x-f x=
      ∫ z : Ambient d,Heat.kernel d (ρ^2) z • (f (x-z)-f x) := by
    calc
      vectorHeatConvolution d f (ρ^2) x-f x=
          (∫ z : Ambient d,Heat.kernel d (ρ^2) z • f (x-z))-
            (∫ z : Ambient d,Heat.kernel d (ρ^2) z • f x) := by rw [hec];rfl
      _=∫ z : Ambient d,Heat.kernel d (ρ^2) z • f (x-z)-Heat.kernel d (ρ^2) z • f x :=
        (integral_sub hi hc).symm
      _=∫ z : Ambient d,Heat.kernel d (ρ^2) z • (f (x-z)-f x) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by simp only [smul_sub]
  obtain ⟨hm,hMoment⟩ := heat_kernel_first_moment_scale d ρ hρ
  have hb (z : Ambient d) : ‖Heat.kernel d (ρ^2) z • (f (x-z)-f x)‖≤
      L*(Heat.kernel d (ρ^2) z*‖z‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Heat.kernel_pos d ht z)]
    have h := hLip (x-z) x
    have he : (x-z)-x=-z := by abel
    rw [he,norm_neg] at h
    exact (mul_le_mul_of_nonneg_left h (Heat.kernel_pos d ht z).le).trans_eq (by ring)
  rw [heq]
  calc
    ‖∫ z : Ambient d,Heat.kernel d (ρ^2) z • (f (x-z)-f x)‖≤
        ∫ z : Ambient d,‖Heat.kernel d (ρ^2) z • (f (x-z)-f x)‖ := norm_integral_le_integral_norm _
    _≤∫ z : Ambient d,L*(Heat.kernel d (ρ^2) z*‖z‖) :=
      integral_mono_ae hig.norm (hm.const_mul L) (ae_of_all _ hb)
    _=L*(Real.sqrt 2*ρ)*(∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d) := by
      rw [integral_const_mul,hMoment]
      ring

theorem compact_heat_C2_error (d : ℕ) (f : Ambient d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (M : ℝ) (hM : 0≤M) (hBound : ∀ x,∀ k : ℕ,k≤3 → ‖iteratedFDeriv ℝ k f x‖≤M)
    (ρ : ℝ) (hρ : 0<ρ) (x : Ambient d) (n : ℕ) (hn : n≤2) :
    ‖iteratedFDeriv ℝ n (heatConvolution d f (ρ^2)) x-iteratedFDeriv ℝ n f x‖≤
      M*(Real.sqrt 2*ρ)*(∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d) := by
  have hDn : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (m := ∞) (by simp)
  have hLip : ∀ a b,‖iteratedFDeriv ℝ n f a-iteratedFDeriv ℝ n f b‖≤M*‖a-b‖ := by
    intro a b
    apply (convex_univ : Convex ℝ (univ : Set (Ambient d))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hDn.differentiable (by simp) z) (fun z _ => ?_) (mem_univ b) (mem_univ a)
    rw [norm_fderiv_iteratedFDeriv]
    exact hBound z (n+1) (by omega)
  rw [compact_heat_iteratedFDeriv_input_eq d f hf hComp (ρ^2) (sq_pos_of_pos hρ) n]
  exact vectorHeat_lipschitz_error d (iteratedFDeriv ℝ n f) hDn.continuous
    (hComp.iteratedFDeriv n) M hM hLip ρ hρ x

theorem compact_heat_C2_approx_uniform (d : ℕ) (M : ℝ) (hM : 0≤M) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      ∀ (f : Ambient d → ℝ),ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∀ x,∀ k : ℕ,k≤3 → ‖iteratedFDeriv ℝ k f x‖≤M) → ∀ x,∀ n : ℕ,n≤2 →
          ‖iteratedFDeriv ℝ n (heatConvolution d f (ρ^2)) x-iteratedFDeriv ℝ n f x‖≤ε := by
  intro ε hε
  have hLim : Tendsto (fun ρ : ℝ => M*(Real.sqrt 2*ρ)*
      (∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ρ : ℝ => M*(Real.sqrt 2*ρ)*
        (∫ z : Ambient d,‖z‖ ∂Heat.standardGaussian d)) := by fun_prop
    simpa only [mul_zero,zero_mul] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [(tendsto_order.mp hLim).2 ε hε,self_mem_nhdsWithin] with ρ hρE hρ
  intro f hf hComp hBound x n hn
  exact (compact_heat_C2_error d f hf hComp M hM hBound ρ hρ x n hn).trans hρE.le

end HarmonicMeasure.Annular

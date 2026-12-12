module

public import SmallTimeTailIntegral
public import CompactHeatApproximation

@[expose] public section


/-! True uniform local C2 convergence of heat regularization. A compact
smooth localization is compared with the literal input; its off-neighborhood
remainder is controlled by the proved Gaussian tail theorem. Neither heat
convergence nor any derivative identity is assumed. -/
noncomputable section
open Filter MeasureTheory Metric Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem sqrt_tendsto_nhdsGT_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.sqrt_pos.mpr ht

theorem local_heat_C2_approx_uniform (d : ℕ) [NeZero d]
    (P : ℕ) (C M R r : ℝ) (hC : 0≤C) (hM : 0≤M) (hR : 0≤R) (hr : 0<r) :
    ∀ ε : ℝ,0<ε → ∀ᶠ t : ℝ in 𝓝[>] 0,
      ∀ (f L : Ambient d → ℝ),Measurable f → (∀ y,‖f y‖≤C*(1+‖y‖)^P) →
        ContDiff ℝ (⊤ : ℕ∞) L → HasCompactSupport L →
        (∀ y,∀ k : ℕ,k≤3 → ‖iteratedFDeriv ℝ k L y‖≤M) →
        ∀ x : Ambient d,‖x‖≤R → (∀ y,‖x-y‖<r → f y=L y) →
          ∀ n : ℕ,n≤2 → ‖iteratedFDeriv ℝ n (heatConvolution d f t) x-iteratedFDeriv ℝ n f x‖≤ε := by
  intro ε hε
  have hCmp := sqrt_tendsto_nhdsGT_zero.eventually (compact_heat_C2_approx_uniform d M hM (ε/2) (half_pos hε))
  have hTail := polynomial_heat_vanishing_tail_uniform d P (C+M) R r (by linarith) hR hr (ε/2) (half_pos hε)
  filter_upwards [hCmp,hTail,self_mem_nhdsWithin] with t htCmp htTail ht
  intro f L hf hfBound hL hComp hLBound x hx hLocal n hn
  have hL₀ (y : Ambient d) : ‖L y‖≤M := by
    simpa only [norm_iteratedFDeriv_zero] using hLBound y 0 (by norm_num)
  let F : Ambient d → ℝ := fun y => f y-L y
  have hFmeas : Measurable F := hf.sub hL.continuous.measurable
  have hFBound (y : Ambient d) : ‖F y‖≤(C+M)*(1+‖y‖)^P := by
    have hone : 1≤(1+‖y‖)^P := one_le_pow₀ (by linarith [norm_nonneg y])
    calc
      ‖F y‖≤‖f y‖+‖L y‖ := norm_sub_le _ _
      _≤C*(1+‖y‖)^P+M := add_le_add (hfBound y) (hL₀ y)
      _≤C*(1+‖y‖)^P+M*(1+‖y‖)^P := add_le_add le_rfl (le_mul_of_one_le_right hM hone)
      _=(C+M)*(1+‖y‖)^P := by ring
  have hFzero (y : Ambient d) (hy : ‖x-y‖<r) : F y=0 := by
    dsimp only [F]
    rw [hLocal y hy,sub_self]
  have hNear : f=ᶠ[𝓝 x] L := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    apply hLocal y
    change dist y x<r at hy
    simpa only [dist_eq_norm,norm_sub_rev] using hy
  have hJets : iteratedFDeriv ℝ n f x=iteratedFDeriv ℝ n L x :=
    (hNear.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds
  have hiL (z : Ambient d) := gaussian_heat_convolution_integrable d L hL.continuous.measurable
    0 M hM (by simpa using hL₀) ht z
  have hiF (z : Ambient d) := gaussian_heat_convolution_integrable d F hFmeas
    P (C+M) (by linarith) hFBound ht z
  have hHeat : heatConvolution d f t=heatConvolution d L t+heatConvolution d F t := by
    funext z
    dsimp only [heatConvolution,Pi.add_apply]
    rw [←integral_add (hiL z) (hiF z)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [F];ring
  have hHCmp : ContDiff ℝ 3 (heatConvolution d L t) :=
    polynomial_heat_contDiff_three d L hL.continuous.measurable 0 M hM (by simpa using hL₀) t ht
  have hHTail : ContDiff ℝ 3 (heatConvolution d F t) :=
    polynomial_heat_contDiff_three d F hFmeas P (C+M) (by linarith) hFBound t ht
  have hn3 : (n : WithTop ℕ∞)≤3 := by exact_mod_cast (show n≤3 by omega)
  have hLerr := htCmp L hL hComp hLBound x n hn
  rw [Real.sq_sqrt ht.le] at hLerr
  have hFerr := htTail F hFmeas hFBound x hx hFzero n (by omega)
  rw [hHeat,iteratedFDeriv_add_apply (hHCmp.contDiffAt.of_le hn3) (hHTail.contDiffAt.of_le hn3),hJets]
  calc
    ‖(iteratedFDeriv ℝ n (heatConvolution d L t) x+iteratedFDeriv ℝ n (heatConvolution d F t) x)-
        iteratedFDeriv ℝ n L x‖=
      ‖(iteratedFDeriv ℝ n (heatConvolution d L t) x-iteratedFDeriv ℝ n L x)+
        iteratedFDeriv ℝ n (heatConvolution d F t) x‖ := by congr 1;abel
    _≤‖iteratedFDeriv ℝ n (heatConvolution d L t) x-iteratedFDeriv ℝ n L x‖+
        ‖iteratedFDeriv ℝ n (heatConvolution d F t) x‖ := norm_add_le _ _
    _≤ε/2+ε/2 := add_le_add hLerr hFerr
    _=ε := by ring

end HarmonicMeasure.Annular

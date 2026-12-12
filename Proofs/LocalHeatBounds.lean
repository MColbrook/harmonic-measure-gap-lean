module

public import LocalHeatGluing
public import PolynomialHeatCompactness

@[expose] public section


/-! True local C3 bounds down to heat time zero. Compact-input derivatives
are bounded by their actual input derivatives; the off-neighbourhood
remainder has uniformly small Gaussian tails. No limit-positivity premise. -/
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

theorem vectorHeat_uniform_bound (d : ℕ) (f : Ambient d → F) (hf : Continuous f)
    (hComp : HasCompactSupport f) (M : ℝ) (hM : 0≤M) (hBound : ∀ x,‖f x‖≤M)
    (t : ℝ) (ht : 0<t) (x : Ambient d) : ‖vectorHeatConvolution d f t x‖≤M := by
  have hi := vectorHeat_integrable_compact d f hf hComp t ht x
  have hDom : Integrable (fun z : Ambient d => Heat.kernel d t z*M) :=
    (Heat.kernel_integrable d ht).mul_const M
  have hb (z : Ambient d) : ‖Heat.kernel d t z • f (x-z)‖≤Heat.kernel d t z*M := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Heat.kernel_pos d ht z)]
    exact mul_le_mul_of_nonneg_left (hBound _) (Heat.kernel_pos d ht z).le
  change ‖∫ z : Ambient d,Heat.kernel d t z • f (x-z)‖≤M
  calc
    ‖∫ z : Ambient d,Heat.kernel d t z • f (x-z)‖≤
        ∫ z : Ambient d,‖Heat.kernel d t z • f (x-z)‖ := norm_integral_le_integral_norm _
    _≤∫ z : Ambient d,Heat.kernel d t z*M := integral_mono_ae hi.norm hDom (ae_of_all _ hb)
    _=M := by rw [integral_mul_const,Heat.kernel_integral d ht,one_mul]

theorem compact_heat_iteratedFDeriv_bound (d : ℕ) (f : Ambient d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (M : ℝ) (hM : 0≤M) (n : ℕ) (hBound : ∀ x,‖iteratedFDeriv ℝ n f x‖≤M)
    (t : ℝ) (ht : 0<t) (x : Ambient d) :
    ‖iteratedFDeriv ℝ n (heatConvolution d f t) x‖≤M := by
  rw [compact_heat_iteratedFDeriv_input_eq d f hf hComp t ht n]
  exact vectorHeat_uniform_bound d (iteratedFDeriv ℝ n f)
    (hf.iteratedFDeriv_right (m := ∞) (by simp)).continuous
    (hComp.iteratedFDeriv n) M hM hBound t ht x

theorem local_heat_uniform_C3_bound (d : ℕ) [NeZero d]
    (P : ℕ) (C M R r : ℝ) (hC : 0≤C) (hM : 0≤M) (hR : 0≤R) (hr : 0<r) :
    ∃ B : ℝ,0<B ∧ ∀ (f L : Ambient d → ℝ),Measurable f →
      (∀ y,‖f y‖≤C*(1+‖y‖)^P) → ContDiff ℝ (⊤ : ℕ∞) L → HasCompactSupport L →
      (∀ y,∀ k : ℕ,k≤3 → ‖iteratedFDeriv ℝ k L y‖≤M) →
        ∀ t : ℝ,0<t → t≤1 → ∀ x : Ambient d,‖x‖≤R →
          (∀ y,‖x-y‖<r → f y=L y) → ∀ n : ℕ,n≤3 →
            ‖iteratedFDeriv ℝ n (heatConvolution d f t) x‖≤B := by
  have hTail := polynomial_heat_vanishing_tail_uniform d P (C+M) R r (by linarith) hR hr 1 (by norm_num)
  obtain ⟨a,ha,haTail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hTail
  let δ : ℝ := min a (1/2)
  have hδ : 0<δ := lt_min ha (by norm_num)
  have hδ1 : δ≤1 := (min_le_right a (1/2)).trans (by norm_num)
  obtain ⟨B,hB,hPositive⟩ := polynomial_heat_uniform_C3_bound d P C δ 1 R hC hδ hδ1 hR
  refine ⟨max (M+1) B,lt_max_of_lt_right hB,?_⟩
  intro f L hf hfBound hL hComp hLBound t ht ht1 x hx hLocal n hn
  by_cases hδt : δ≤t
  · exact (hPositive f hf hfBound t hδt ht1 x hx n hn).trans (le_max_right _ _)
  have htδ : t<δ := lt_of_not_ge hδt
  have htTail := haTail (show t∈Ioo 0 a from ⟨ht,htδ.trans_le (min_le_left _ _)⟩)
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
    dsimp only [F];rw [hLocal y hy,sub_self]
  have hiL (z : Ambient d) := gaussian_heat_convolution_integrable d L hL.continuous.measurable
    0 M hM (by simpa using hL₀) ht z
  have hiF (z : Ambient d) := gaussian_heat_convolution_integrable d F hFmeas
    P (C+M) (by linarith) hFBound ht z
  have hHeat : heatConvolution d f t=heatConvolution d L t+heatConvolution d F t := by
    funext z;dsimp only [heatConvolution,Pi.add_apply]
    rw [←integral_add (hiL z) (hiF z)]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by dsimp only [F];ring
  have hHCmp : ContDiff ℝ 3 (heatConvolution d L t) :=
    polynomial_heat_contDiff_three d L hL.continuous.measurable 0 M hM (by simpa using hL₀) t ht
  have hHTail : ContDiff ℝ 3 (heatConvolution d F t) :=
    polynomial_heat_contDiff_three d F hFmeas P (C+M) (by linarith) hFBound t ht
  have hn3 : (n : WithTop ℕ∞)≤3 := by exact_mod_cast hn
  rw [hHeat,iteratedFDeriv_add_apply (hHCmp.contDiffAt.of_le hn3) (hHTail.contDiffAt.of_le hn3)]
  calc
    ‖iteratedFDeriv ℝ n (heatConvolution d L t) x+iteratedFDeriv ℝ n (heatConvolution d F t) x‖≤
        ‖iteratedFDeriv ℝ n (heatConvolution d L t) x‖+‖iteratedFDeriv ℝ n (heatConvolution d F t) x‖ := norm_add_le _ _
    _≤M+1 := add_le_add (compact_heat_iteratedFDeriv_bound d L hL hComp M hM n
      (fun y => hLBound y n hn) t ht x) (htTail F hFmeas hFBound x hx hFzero n hn)
    _≤max (M+1) B := le_max_left _ _

end HarmonicMeasure.Annular

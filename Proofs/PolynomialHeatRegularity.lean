module

public import PolynomialHeatDerivativeIntegrals
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! Differentiation of the literal heat convolution is derived using the
proved Gaussian envelopes. No derivative identity, integrability or C2
regularity of the resulting heat function is assumed. -/
noncomputable section
open Filter MeasureTheory Metric Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000

def heatJetIntegral (d n : ℕ) (f : Ambient d → ℝ) (t : ℝ) (x : Ambient d) :
    Ambient d [×n]→L[ℝ] ℝ := ∫ y,f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)

theorem norm_le_center_add_one_of_mem_ball {E : Type*} [NormedAddCommGroup E]
    (x₀ x : E) (hx : x∈ball x₀ 1) : ‖x‖≤‖x₀‖+1 := by
  have ht : ‖x‖≤‖x-x₀‖+‖x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-x₀) x₀
  rw [mem_ball,dist_eq_norm] at hx
  linarith

theorem heatJetIntegral_continuous (d : ℕ) [NeZero d] (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) (n : ℕ) (hn : n≤3)
    (t : ℝ) (ht : 0<t) : Continuous (heatJetIntegral d n f t) := by
  have hDn : Continuous (iteratedFDeriv ℝ n (Heat.kernel d t)) :=
    ((Heat.kernel_contDiff d t).iteratedFDeriv_right (m := ∞) (by simp)).continuous
  apply continuous_iff_continuousAt.mpr
  intro x₀
  let R : ℝ := ‖x₀‖+1
  have hR : 0≤R := by dsimp only [R];positivity
  have hint : Integrable (polynomialHeatEnvelope d P C t t R) :=
    (integrable_polynomial_mul_gaussian (E := Ambient d) (P+3) (1/(8*t)) (by positivity)).const_mul _
  unfold heatJetIntegral
  apply tendsto_integral_filter_of_dominated_convergence (polynomialHeatEnvelope d P C t t R)
  · exact Eventually.of_forall fun x => hf.aestronglyMeasurable.smul
      ((hDn.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
    exact ae_of_all _ (polynomial_heat_derivative_domination d P C t t R hC ht hR f hbound
      n hn t le_rfl le_rfl x (norm_le_center_add_one_of_mem_ball x₀ x hx))
  · exact hint
  · exact ae_of_all _ fun y => by
      have hsub : Continuous (fun x : Ambient d => x-y) := continuous_id.sub continuous_const
      have hc : Continuous (fun x : Ambient d => f y • iteratedFDeriv ℝ n (Heat.kernel d t) (x-y)) :=
        (continuous_const : Continuous (fun _ : Ambient d => f y)).smul (hDn.comp hsub)
      exact hc.continuousAt.tendsto

theorem heatJetIntegral_hasFDerivAt (d : ℕ) [NeZero d] (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) (n : ℕ) (hn : n≤2)
    (t : ℝ) (ht : 0<t) (x₀ : Ambient d) :
    HasFDerivAt (heatJetIntegral d n f t)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Ambient d) ℝ)
        (heatJetIntegral d (n+1) f t x₀)) x₀ := by
  let R : ℝ := ‖x₀‖+1
  have hR : 0≤R := by dsimp only [R];positivity
  have hDn : ContDiff ℝ ∞ (iteratedFDeriv ℝ n (Heat.kernel d t)) :=
    (Heat.kernel_contDiff d t).iteratedFDeriv_right (m := ∞) (by simp)
  have hDD : Continuous (fderiv ℝ (iteratedFDeriv ℝ n (Heat.kernel d t))) :=
    (hDn.fderiv_right (m := ∞) (by simp)).continuous
  have hint : Integrable (polynomialHeatEnvelope d P C t t R) :=
    (integrable_polynomial_mul_gaussian (E := Ambient d) (P+3) (1/(8*t)) (by positivity)).const_mul _
  obtain ⟨B,hB,hAll⟩ := polynomial_heat_derivative_integrals_bounded d P C t t R hC ht le_rfl hR
  have hi := (hAll f hf hbound n (by omega) t le_rfl le_rfl x₀ (by dsimp only [R];linarith)).1
  have hd : HasFDerivAt (heatJetIntegral d n f t)
      (∫ y,f y • fderiv ℝ (iteratedFDeriv ℝ n (Heat.kernel d t)) (x₀-y)) x₀ := by
    unfold heatJetIntegral
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun x y => f y • fderiv ℝ (iteratedFDeriv ℝ n (Heat.kernel d t)) (x-y))
      (bound := polynomialHeatEnvelope d P C t t R) (ball_mem_nhds x₀ zero_lt_one)
    · exact Eventually.of_forall fun x => hf.aestronglyMeasurable.smul
        ((hDn.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · exact hi
    · exact hf.aestronglyMeasurable.smul
        ((hDD.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · exact ae_of_all _ fun y x hx => by
        rw [norm_smul,norm_fderiv_iteratedFDeriv]
        simpa only [norm_smul] using polynomial_heat_derivative_domination d P C t t R hC ht hR
          f hbound (n+1) (by omega) t le_rfl le_rfl x
            (norm_le_center_add_one_of_mem_ball x₀ x hx) y
    · exact hint
    · exact ae_of_all _ fun y x _ => by
        have hs : HasFDerivAt (fun z : Ambient d => z-y) (ContinuousLinearMap.id ℝ _) x :=
          (hasFDerivAt_id x).sub_const y
        have h := ((hDn.differentiable (by simp) (x-y)).hasFDerivAt.comp x hs).const_smul (f y)
        convert h using 1
        · rfl
        · simp only [ContinuousLinearMap.comp_id]
  have he : (∫ y,f y • fderiv ℝ (iteratedFDeriv ℝ n (Heat.kernel d t)) (x₀-y))=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Ambient d) ℝ)
        (heatJetIntegral d (n+1) f t x₀) := by
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Ambient d) ℝ
    calc
      (∫ y,f y • fderiv ℝ (iteratedFDeriv ℝ n (Heat.kernel d t)) (x₀-y))=
          ∫ y,L (f y • iteratedFDeriv ℝ (n+1) (Heat.kernel d t) (x₀-y)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          rw [fderiv_iteratedFDeriv]
          simp only [Function.comp_apply,map_smul,L]
      _=L (heatJetIntegral d (n+1) f t x₀) :=
        L.toContinuousLinearEquiv.integral_comp_comm _
  rw [he] at hd
  exact hd

end HarmonicMeasure.Annular

module

public import PolynomialHeatRegularity

@[expose] public section


/-! True C3 regularity and derivative identities of the literal heat
convolution. The previous dominated-integral proofs supply every analytic
hypothesis; only measurability and an actual polynomial bound are inputs. -/
noncomputable section
open Filter MeasureTheory Metric Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem heatJetIntegral_contDiff (d : ℕ) [NeZero d] (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) (t : ℝ) (ht : 0<t)
    (n m : ℕ) (hnm : n+m≤3) : ContDiff ℝ m (heatJetIntegral d n f t) := by
  induction m generalizing n with
  | zero =>
    exact contDiff_zero.mpr (heatJetIntegral_continuous d f hf P C hC hbound n (by omega) t ht)
  | succ m ih =>
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Ambient d) ℝ
    have hd (x : Ambient d) := heatJetIntegral_hasFDerivAt d f hf P C hC hbound n (by omega) t ht x
    have heq : fderiv ℝ (heatJetIntegral d n f t)=fun x => L (heatJetIntegral d (n+1) f t x) :=
      funext fun x => (hd x).fderiv
    change ContDiff ℝ ((m : WithTop ℕ∞)+1) (heatJetIntegral d n f t)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    rw [heq]
    exact L.toContinuousLinearEquiv.contDiff.comp (ih (n+1) (by omega))

theorem heatJetIntegral_zero_eq (d : ℕ) (f : Ambient d → ℝ) (t : ℝ) (x : Ambient d) :
    heatJetIntegral d 0 f t x=
      (continuousMultilinearCurryFin0 ℝ (Ambient d) ℝ).symm (heatConvolution d f t x) := by
  let L := continuousMultilinearCurryFin0 ℝ (Ambient d) ℝ
  rw [heatConvolution_eq_reflected]
  calc
    heatJetIntegral d 0 f t x=∫ y,L.symm (Heat.kernel d t (x-y)*f y) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change f y • L.symm (Heat.kernel d t (x-y))=L.symm (Heat.kernel d t (x-y)*f y)
        rw [mul_comm (Heat.kernel d t (x-y)) (f y),←smul_eq_mul,map_smul]
    _=L.symm (∫ y,Heat.kernel d t (x-y)*f y) := L.symm.toContinuousLinearEquiv.integral_comp_comm _

theorem polynomial_heat_contDiff_three (d : ℕ) [NeZero d] (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) (t : ℝ) (ht : 0<t) :
    ContDiff ℝ 3 (heatConvolution d f t) := by
  let L := continuousMultilinearCurryFin0 ℝ (Ambient d) ℝ
  have heq : heatConvolution d f t=fun x => L (heatJetIntegral d 0 f t x) := by
    funext x
    have h := congrArg L (heatJetIntegral_zero_eq d f t x)
    simpa only [LinearIsometryEquiv.apply_symm_apply,L] using h.symm
  rw [heq]
  exact L.toContinuousLinearEquiv.contDiff.comp
    (heatJetIntegral_contDiff d f hf P C hC hbound t ht 0 3 (by norm_num))

theorem polynomial_heat_iteratedFDeriv_eq (d : ℕ) [NeZero d] (f : Ambient d → ℝ)
    (hf : Measurable f) (P : ℕ) (C : ℝ) (hC : 0≤C)
    (hbound : ∀ y,‖f y‖≤C*(1+‖y‖)^P) (t : ℝ) (ht : 0<t)
    (n : ℕ) (hn : n≤3) :
    iteratedFDeriv ℝ n (heatConvolution d f t)=heatJetIntegral d n f t := by
  induction n with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp]
    exact (heatJetIntegral_zero_eq d f t x).symm
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left,ih (by omega)]
    funext x
    simp only [Function.comp_apply,(heatJetIntegral_hasFDerivAt d f hf P C hC hbound n
      (by omega) t ht x).fderiv,LinearIsometryEquiv.symm_apply_apply]

end HarmonicMeasure.Annular

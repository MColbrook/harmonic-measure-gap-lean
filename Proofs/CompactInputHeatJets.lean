module

public import CompactInputHeatDerivative
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! Actual heat derivatives commute with every derivative of a globally
smooth compactly supported input. Mathlib's compact-input convolution
proof is used at each step, and all integrability is established there. -/
noncomputable section
open Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff Convolution
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

def inputHeatJet (d n : ℕ) (f : Ambient d → ℝ) (t : ℝ) (x : Ambient d) :
    Ambient d [×n]→L[ℝ] ℝ := vectorHeatConvolution d (iteratedFDeriv ℝ n f) t x

theorem inputHeatJet_hasFDerivAt (d n : ℕ) (f : Ambient d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (t : ℝ) (ht : 0<t) (x : Ambient d) :
    HasFDerivAt (inputHeatJet d n f t)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Ambient d) ℝ)
        (inputHeatJet d (n+1) f t x)) x := by
  have hDn : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := hf.iteratedFDeriv_right (m := ∞) (by simp)
  have hd := vectorHeat_hasFDerivAt_compact d (iteratedFDeriv ℝ n f)
    (hDn.of_le (by simp)) (hComp.iteratedFDeriv n) t ht x
  let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Ambient d) ℝ
  have he : vectorHeatConvolution d (fderiv ℝ (iteratedFDeriv ℝ n f)) t x=
      L (inputHeatJet d (n+1) f t x) := by
    calc
      vectorHeatConvolution d (fderiv ℝ (iteratedFDeriv ℝ n f)) t x=
          ∫ z,L (Heat.kernel d t z • iteratedFDeriv ℝ (n+1) f (x-z)) := by
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          rw [fderiv_iteratedFDeriv]
          simp only [Function.comp_apply,map_smul,L]
      _=L (inputHeatJet d (n+1) f t x) := L.toContinuousLinearEquiv.integral_comp_comm _
  rw [he] at hd
  exact hd

theorem inputHeatJet_zero_eq (d : ℕ) (f : Ambient d → ℝ) (t : ℝ) (x : Ambient d) :
    inputHeatJet d 0 f t x=
      (continuousMultilinearCurryFin0 ℝ (Ambient d) ℝ).symm (heatConvolution d f t x) := by
  let L := continuousMultilinearCurryFin0 ℝ (Ambient d) ℝ
  calc
    inputHeatJet d 0 f t x=∫ z,L.symm (Heat.kernel d t z*f (x-z)) := by
      apply integral_congr_ae
      exact ae_of_all _ fun z => by
        change Heat.kernel d t z • L.symm (f (x-z))=L.symm (Heat.kernel d t z*f (x-z))
        rw [←smul_eq_mul,map_smul]
    _=L.symm (heatConvolution d f t x) := L.symm.toContinuousLinearEquiv.integral_comp_comm _

theorem compact_heat_iteratedFDeriv_input_eq (d : ℕ) (f : Ambient d → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (t : ℝ) (ht : 0<t) (n : ℕ) :
    iteratedFDeriv ℝ n (heatConvolution d f t)=inputHeatJet d n f t := by
  induction n with
  | zero =>
    funext x
    rw [iteratedFDeriv_zero_eq_comp]
    exact (inputHeatJet_zero_eq d f t x).symm
  | succ n ih =>
    rw [iteratedFDeriv_succ_eq_comp_left,ih]
    funext x
    simp only [Function.comp_apply,(inputHeatJet_hasFDerivAt d n f hf hComp t ht x).fderiv,
      LinearIsometryEquiv.symm_apply_apply]

end HarmonicMeasure.Annular

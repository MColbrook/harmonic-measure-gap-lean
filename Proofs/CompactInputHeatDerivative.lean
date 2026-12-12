module

public import GaussianHeatConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section


/-! Heat differentiation on the compactly supported input. This directly
reuses Mathlib's HasCompactSupport.hasFDerivAt_convolution_right and its
actual convolution-integrability theorem, with the normalized heat kernel. -/
noncomputable section
open Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff Convolution
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def vectorHeatConvolution (d : ℕ) (f : Ambient d → F) (t : ℝ) (x : Ambient d) : F :=
  ∫ z,Heat.kernel d t z • f (x-z)

theorem vectorHeat_integrable_compact (d : ℕ) (f : Ambient d → F)
    (hf : Continuous f) (hComp : HasCompactSupport f) (t : ℝ) (ht : 0<t) (x : Ambient d) :
    Integrable (fun z => Heat.kernel d t z • f (x-z)) := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  exact hComp.convolutionExists_right L (Heat.kernel_integrable d ht).locallyIntegrable hf x

theorem vectorHeat_hasFDerivAt_compact (d : ℕ) (f : Ambient d → F)
    (hf : ContDiff ℝ 1 f) (hComp : HasCompactSupport f) (t : ℝ) (ht : 0<t) (x : Ambient d) :
    HasFDerivAt (vectorHeatConvolution d f t) (vectorHeatConvolution d (fderiv ℝ f) t x) x := by
  let L : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have h := hComp.hasFDerivAt_convolution_right L (Heat.kernel_integrable d ht).locallyIntegrable hf x
  have hfun : (Heat.kernel d t ⋆[L,volume] f)=vectorHeatConvolution d f t := rfl
  have hD : ((Heat.kernel d t ⋆[L.precompR (Ambient d),volume] fderiv ℝ f) x)=
      vectorHeatConvolution d (fderiv ℝ f) t x := by
    apply integral_congr_ae
    exact ae_of_all _ fun z => by ext v;rfl
  rw [hfun,hD] at h
  exact h

end HarmonicMeasure.Annular

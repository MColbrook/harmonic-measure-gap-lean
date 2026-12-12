module

public import PDEFoundation.PDE.HarmonicKernel
public import PDEFoundation.Analysis.HilbertDictionary
public import NewtonianBasic

@[expose] public section


/-! The genuine normalized radial mollifier from the attributed Apache-2.0
EllipticRegularityLean HarmonicKernel port, transported to the paper's actual
Euclidean Hilbert space by the proved continuous-linear and volume dictionary.
No approximate-identity or mean-value property is assumed.
-/

noncomputable section
open Set MeasureTheory Metric
open scoped ContDiff

namespace HarmonicMeasure.Potential

def radialMollifier (d : ℕ) (s : ℝ) (x : Euclidean d) : ℝ :=
  PDE.harmonicKernelScaled s (PDE.Internal.toHilbert.symm x)

theorem radialMollifier_eq_profile (d : ℕ) (s : ℝ) (x : Euclidean d) :
    radialMollifier d s x = PDE.harmonicKernelScaledProfile d s (‖x‖^2) := by
  rw [radialMollifier, PDE.harmonicKernelScaled_eq_profile]
  congr 1
  rw [←PDE.vecEuclideanNorm_sq, PDE.Internal.toHilbert_symm_apply,
    ←PDE.HilbertVec.norm_eq_vecEuclideanNorm x]

theorem radialMollifier_contDiff (d : ℕ) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (radialMollifier d s) :=
  PDE.harmonicKernelScaled_smooth s |>.comp PDE.Internal.toHilbert.symm.contDiff

theorem radialMollifier_hasCompactSupport (d : ℕ) {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (radialMollifier d s) :=
  (PDE.harmonicKernelScaled_hasCompactSupport hs).comp_homeomorph PDE.Internal.toHilbert.symm.toHomeomorph

theorem radialMollifier_integral_one (d : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x, radialMollifier d s x) = 1 := by
  calc
    _ = ∫ y : PDE.Vec d, radialMollifier d s (PDE.Internal.toHilbert y) :=
      (PDE.Internal.measurePreserving_toHilbert.integral_comp
        PDE.Internal.toHilbert.toHomeomorph.measurableEmbedding (radialMollifier d s)).symm
    _ = 1 := by
      simpa only [radialMollifier, ContinuousLinearEquiv.symm_apply_apply] using
        PDE.harmonicKernelScaled_integral_eq_one hs

theorem radialMollifier_neg (d : ℕ) (s : ℝ) (x : Euclidean d) :
    radialMollifier d s (-x) = radialMollifier d s x := by
  simp only [radialMollifier_eq_profile, norm_neg]


end HarmonicMeasure.Potential

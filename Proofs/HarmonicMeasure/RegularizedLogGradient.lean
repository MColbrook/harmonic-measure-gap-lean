module

public import HarmonicMeasure.Reduction.CurvatureRegularity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section


/-! Actual regularized log-gradient calculus for the heat estimates. The
vector field and Hessian terms are literal differential expressions.
The regularization is smooth at critical points for every ε>0. -/

noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace

namespace HarmonicMeasure.Contact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def regularizedLogNorm (ε : ℝ) (a : E) : ℝ :=
  (1/2 : ℝ)*Real.log (‖a‖^2+ε^2)

def regularizedNormalSecond (ε : ℝ) (H : E →L[ℝ] E) (a : E) : ℝ :=
  inner ℝ a (H a)/(‖a‖^2+ε^2)

theorem regularized_denominator_pos {ε : ℝ} (hε : 0<ε) (a : E) :
    0<‖a‖^2+ε^2 := by nlinarith [sq_nonneg ‖a‖,sq_pos_of_pos hε]

theorem regularizedLogNorm_hasFDerivAt {ε : ℝ} (hε : 0<ε) (a : E) :
    HasFDerivAt (regularizedLogNorm ε)
      ((‖a‖^2+ε^2)⁻¹ • innerSL ℝ a) a := by
  have hd := regularized_denominator_pos hε a
  have hs : HasFDerivAt (fun y : E => ‖y‖^2) (2 • innerSL ℝ a) a := by
    simpa using (hasFDerivAt_id a).norm_sq
  have hl := ((Real.hasDerivAt_log hd.ne').comp_hasFDerivAt a (hs.add_const (ε^2))).const_mul (1/2 : ℝ)
  convert! hl using 1
  ext b
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,smul_eq_mul]
  ring

theorem regularizedNormalSecond_abs_le {ε : ℝ} (hε : 0<ε) (H : E →L[ℝ] E) (a : E) :
    |regularizedNormalSecond ε H a|≤‖H‖ := by
  have hd := regularized_denominator_pos hε a
  rw [regularizedNormalSecond,abs_div,abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  calc
    |inner ℝ a (H a)|≤‖a‖*‖H a‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖H‖*‖a‖^2 := by
      have hb := mul_le_mul_of_nonneg_left (H.le_opNorm a) (norm_nonneg a)
      nlinarith
    _ ≤ ‖H‖*(‖a‖^2+ε^2) := by nlinarith [mul_nonneg (norm_nonneg H) (sq_nonneg ε)]

def regularizedLogGradient {d : ℕ} (v : Ambient d → ℝ) (ε : ℝ) (x : Ambient d) : Ambient d :=
  regularizedLogNorm ε (gradient v x) • gradient v x

theorem regularizedLogGradient_fderiv (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) {ε : ℝ} (hε : 0<ε) (x : Ambient d) :
    fderiv ℝ (regularizedLogGradient v ε) x =
      regularizedLogNorm ε (gradient v x) • rawHessian v x+
        (((‖gradient v x‖^2+ε^2)⁻¹ • innerSL ℝ (gradient v x)) ∘L rawHessian v x).smulRight
          (gradient v x) := by
  have hG := ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt
  have hl := (regularizedLogNorm_hasFDerivAt hε (gradient v x)).comp x hG
  have hp := hl.smul hG
  exact hp.fderiv

theorem regularizedLogGradient_trace (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) {ε : ℝ} (hε : 0<ε) (x : Ambient d) :
    LinearMap.trace ℝ (Ambient d) (fderiv ℝ (regularizedLogGradient v ε) x).toLinearMap =
      regularizedLogNorm ε (gradient v x)*hessianTrace v x+
        regularizedNormalSecond ε (rawHessian v x) (gradient v x) := by
  rw [regularizedLogGradient_fderiv d v hv hε x]
  change LinearMap.trace ℝ (Ambient d)
    (regularizedLogNorm ε (gradient v x) • (rawHessian v x).toLinearMap+
      ((((‖gradient v x‖^2+ε^2)⁻¹ • innerSL ℝ (gradient v x)) ∘L rawHessian v x).toLinearMap.smulRight
        (gradient v x))) = _
  rw [map_add,map_smul,LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,innerSL_apply_apply,smul_eq_mul]
  dsimp [hessianTrace,regularizedNormalSecond]
  ring


end HarmonicMeasure.Contact

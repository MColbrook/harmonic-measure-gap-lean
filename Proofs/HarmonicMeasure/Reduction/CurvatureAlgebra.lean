module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section


/-!
Raw Hessian, W = |grad v|^2/v and the negative tangential trace.  The
pointwise estimates are algebraic; this file does not assume the desired
weighted mean or prove the heat/PDE identities.
-/
noncomputable section
open scoped InnerProductSpace

namespace HarmonicMeasure.Reduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def unitGradient (a : E) : E := ‖a‖⁻¹ • a

def normalSecond (H : E →L[ℝ] E) (a : E) : ℝ :=
  ⟪unitGradient a, H (unitGradient a)⟫_ℝ

def pointWeight (v : ℝ) (a : E) : ℝ := ‖a‖ ^ 2 / v

def pointCurvature (v : ℝ) (a : E) (H : E →L[ℝ] E) : ℝ :=
  if 0 < ‖a‖ then
    (normalSecond H a - LinearMap.trace ℝ E H.toLinearMap) / pointWeight v a
  else 0

def rawHessian (v : E → ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient v) x

def hessianTrace (v : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E (rawHessian v x).toLinearMap

def energyWeight (v : E → ℝ) (x : E) : ℝ := pointWeight (v x) (gradient v x)

def curvature (v : E → ℝ) (x : E) : ℝ :=
  pointCurvature (v x) (gradient v x) (rawHessian v x)

theorem unitGradient_norm_le_one (a : E) : ‖unitGradient a‖ ≤ 1 := by
  by_cases ha : a = 0
  · simp [unitGradient, ha]
  · have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
    simp [unitGradient, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem normalSecond_abs_le (H : E →L[ℝ] E) (a : E) :
    |normalSecond H a| ≤ ‖H‖ := by
  have hn := unitGradient_norm_le_one a
  calc
    |normalSecond H a| ≤ ‖unitGradient a‖ * ‖H (unitGradient a)‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖H‖ * 1) := by
      apply mul_le_mul hn _ (norm_nonneg _) zero_le_one
      exact (H.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    _ = ‖H‖ := by ring

theorem trace_abs_le (d : ℕ) (b : OrthonormalBasis (Fin d) ℝ E)
    (H : E →L[ℝ] E) :
    |LinearMap.trace ℝ E H.toLinearMap| ≤ (d : ℝ) * ‖H‖ := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  calc
    |∑ i : Fin d, ⟪b i, H (b i)⟫_ℝ| ≤
        ∑ i : Fin d, |⟪b i, H (b i)⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖H‖ := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        |⟪b i, H (b i)⟫_ℝ| ≤ ‖b i‖ * ‖H (b i)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖H‖ * 1) := by
          rw [b.norm_eq_one i]
          simpa only [b.norm_eq_one i, one_mul] using H.le_opNorm (b i)
        _ = ‖H‖ := by ring
    _ = (d : ℝ) * ‖H‖ := by simp

theorem pointWeight_nonnegative (v : ℝ) (a : E) (hv : 0 < v) :
    0 ≤ pointWeight v a := div_nonneg (sq_nonneg _) hv.le

theorem pointWeight_pos (v : ℝ) (a : E) (hv : 0 < v) (ha : 0 < ‖a‖) :
    0 < pointWeight v a := div_pos (sq_pos_of_pos ha) hv

theorem weightedCurvature_ge_normalSecond_sub_trace
    (v : ℝ) (a : E) (H : E →L[ℝ] E) (hv : 0 < v)
    (hf : 0 ≤ LinearMap.trace ℝ E H.toLinearMap) :
    normalSecond H a - LinearMap.trace ℝ E H.toLinearMap ≤
      pointWeight v a * pointCurvature v a H := by
  by_cases ha : 0 < ‖a‖
  · rw [pointCurvature, if_pos ha]
    have hW := (pointWeight_pos v a hv ha).ne'
    rw [mul_div_cancel₀ _ hW]
  · have hz : a = 0 := norm_eq_zero.mp (le_antisymm (le_of_not_gt ha) (norm_nonneg _))
    simp [pointCurvature, ha, normalSecond, unitGradient, hz, hf]

theorem weightedCurvature_abs_le (d : ℕ) (b : OrthonormalBasis (Fin d) ℝ E)
    (v : ℝ) (a : E) (H : E →L[ℝ] E) (hv : 0 < v) :
    pointWeight v a * |pointCurvature v a H| ≤ ((d : ℝ) + 1) * ‖H‖ := by
  by_cases ha : 0 < ‖a‖
  · have hW := pointWeight_pos v a hv ha
    rw [pointCurvature, if_pos ha, abs_div, abs_of_pos hW, mul_div_cancel₀ _ hW.ne']
    calc
      |normalSecond H a - LinearMap.trace ℝ E H.toLinearMap| ≤
          |normalSecond H a| + |LinearMap.trace ℝ E H.toLinearMap| := abs_sub _ _
      _ ≤ ‖H‖ + (d : ℝ) * ‖H‖ :=
        add_le_add (normalSecond_abs_le H a) (trace_abs_le d b H)
      _ = ((d : ℝ) + 1) * ‖H‖ := by ring
  · rw [pointCurvature, if_neg ha, abs_zero, mul_zero]
    positivity

end HarmonicMeasure.Reduction


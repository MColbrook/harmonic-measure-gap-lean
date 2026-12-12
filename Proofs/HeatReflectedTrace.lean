module

public import HeatVacancyPDE
public import HeatKernelCalculus

@[expose] public section


/-! Actual Hessian-trace reflection/translation for smooth scalar functions.
This derives the coordinate operator transport from the literal fderiv of
the literal gradient, for subsequent compact-test heat integration by parts. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential BMCompactPDE
open scoped Topology ContDiff

namespace HarmonicMeasure.Heat

theorem rawHessian_comp_const_sub (d : ℕ) {v : Ambient d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x y : Ambient d) :
    rawHessian (fun z => v (x - z)) y = rawHessian v (x - y) := by
  have hg : gradient (fun z => v (x - z)) = fun z => -gradient v (x - z) :=
    funext (gradient_comp_const_sub_actual (hv.differentiable (by simp)) x)
  have hV : HasFDerivAt (gradient v) (rawHessian v (x - y)) (x - y) :=
    ((smooth_gradient d v hv).differentiable (by simp) (x - y)).hasFDerivAt
  have hD : HasFDerivAt (fun z => -gradient v (x - z)) (rawHessian v (x - y)) y := by
    convert! (hV.comp y ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).neg using 1
    simp
  change fderiv ℝ (gradient (fun z => v (x - z))) y = _
  rw [hg]
  exact hD.fderiv

theorem hessianTrace_comp_const_sub (d : ℕ) {v : Ambient d → ℝ}
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x y : Ambient d) :
    hessianTrace (fun z => v (x - z)) y = hessianTrace v (x - y) := by
  unfold hessianTrace
  rw [rawHessian_comp_const_sub d hv x y]

theorem kernel_time_derivative_reflected_trace (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : Ambient d) :
    HasDerivAt (fun s => kernel d s (x - y))
      (hessianTrace (fun z => kernel d t (x - z)) y) t := by
  rw [hessianTrace_comp_const_sub d (kernel_contDiff d t) x y]
  exact kernel_heat_equation d ht (x - y)


end HarmonicMeasure.Heat

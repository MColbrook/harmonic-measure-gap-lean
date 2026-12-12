module

public import HarmonicMeasure.Reduction.CurvatureAlgebra
public import HarmonicMeasure.Reduction.NormalizedTrim
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-!
Measurability and actual integrability of the geometric weighted law, from
smooth positivity and a compact spatial cutoff.  The gradient regularity
argument reuses Mathlib's derivative and Riesz-duality API; the same short
argument appears in Akman's attributed CapacityFoundation port.
-/
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace HarmonicMeasure.Reduction

abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem smooth_gradient (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (gradient v) := by
  change ContDiff ℝ ∞ (fun x => (InnerProductSpace.toDual ℝ (Ambient d)).symm
    (fderiv ℝ v x))
  exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.contDiff.comp (hv.fderiv_right (by simp))

theorem smooth_rawHessian_continuous (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) : Continuous (rawHessian v) :=
  (smooth_gradient d v hv).continuous_fderiv (by simp)

theorem smooth_energyWeight_continuous (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) :
    Continuous (energyWeight v) :=
  ((smooth_gradient d v hv).continuous.norm.pow 2).div hv.continuous
    (fun x => (hpos x).ne')

theorem smooth_hessianTrace_continuous (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) : Continuous (hessianTrace v) := by
  have hH := smooth_rawHessian_continuous d v hv
  unfold hessianTrace
  simp_rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  change Continuous (fun x => ∑ i : Fin d,
    inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) i)
      ((rawHessian v x) ((EuclideanSpace.basisFun (Fin d) ℝ) i)))
  fun_prop

theorem smooth_normalSecond_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) :
    Measurable (fun x => normalSecond (rawHessian v x) (gradient v x)) := by
  letI : MeasurableSpace (Ambient d →L[ℝ] Ambient d) := borel _
  letI : BorelSpace (Ambient d →L[ℝ] Ambient d) := ⟨rfl⟩
  have hg := (smooth_gradient d v hv).continuous.measurable
  have hH := (smooth_rawHessian_continuous d v hv).measurable
  have hn : Measurable (fun x => unitGradient (gradient v x)) := by
    unfold unitGradient
    fun_prop
  have hEval : Continuous (fun p : (Ambient d →L[ℝ] Ambient d) × Ambient d => p.1 p.2) := by
    fun_prop
  have hInner : Continuous (fun p : Ambient d × Ambient d => inner ℝ p.1 p.2) := by
    fun_prop
  exact hInner.measurable.comp (hn.prodMk (hEval.measurable.comp (hH.prodMk hn)))

theorem smooth_curvature_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x) : Measurable (curvature v) := by
  have hg := (smooth_gradient d v hv).continuous.measurable
  have hT := (smooth_hessianTrace_continuous d v hv).measurable
  have hW := (smooth_energyWeight_continuous d v hv hpos).measurable
  have hN := smooth_normalSecond_measurable d v hv
  have hS : MeasurableSet {x | 0 < ‖gradient v x‖} :=
    measurableSet_lt measurable_const hg.norm
  exact Measurable.ite hS ((hN.sub hT).div hW) measurable_const

theorem cutoff_weight_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun x => ψ x * energyWeight v x) volume :=
  (hψ.mul (smooth_energyWeight_continuous d v hv hpos)).integrable_of_hasCompactSupport
    hsupp.mul_right

theorem cutoff_hessianControl_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun x => ψ x * ‖rawHessian v x‖) volume :=
  (hψ.mul (smooth_rawHessian_continuous d v hv).norm).integrable_of_hasCompactSupport
    hsupp.mul_right

theorem cutoff_weighted_curvature_abs_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    Integrable (fun x => (ψ x * energyWeight v x) * |curvature v x|) volume := by
  apply integrable_weighted_abs_of_control volume
    (fun x => ψ x * energyWeight v x) (curvature v)
    (fun x => ψ x * ‖rawHessian v x‖)
    (fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x)))
    (hψ.mul (smooth_energyWeight_continuous d v hv hpos)).measurable
    (smooth_curvature_measurable d v hv hpos) ((d : ℝ) + 1)
    (cutoff_hessianControl_integrable d v ψ hv hψ hsupp)
  intro x
  have h := weightedCurvature_abs_le d (EuclideanSpace.basisFun (Fin d) ℝ)
    (v x) (gradient v x) (rawHessian v x) (hpos x)
  change (ψ x * pointWeight (v x) (gradient v x)) *
    |pointCurvature (v x) (gradient v x) (rawHessian v x)| ≤
      ((d : ℝ) + 1) * (ψ x * ‖rawHessian v x‖)
  calc
    _ = ψ x * (pointWeight (v x) (gradient v x) *
      |pointCurvature (v x) (gradient v x) (rawHessian v x)|) := by ring
    _ ≤ ψ x * (((d : ℝ) + 1) * ‖rawHessian v x‖) := mul_le_mul_of_nonneg_left h (hψ0 x)
    _ = _ := by ring

theorem actual_curvature_law_firstMoment (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hZ : 0 < totalWeight volume (fun x => ψ x * energyWeight v x)) :
    Integrable (fun h : ℝ => h)
      (weightedLaw volume (fun x => ψ x * energyWeight v x) (curvature v)) := by
  exact integrable_weighted_firstMoment volume _ _
    (fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x)))
    (hψ.mul (smooth_energyWeight_continuous d v hv hpos)).measurable hZ
    (smooth_curvature_measurable d v hv hpos)
    (cutoff_weighted_curvature_abs_integrable d v ψ hv hpos hψ hsupp hψ0)

end HarmonicMeasure.Reduction


module

public import HarmonicMeasure.ContactGeometry.ContactMaximum

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

def quadraticBarrier (d : ℕ) (v : Ambient d → ℝ) (r : ℝ)
    (y : Ambient d) (ε : ℝ) (z : Ambient d) : ℝ :=
  v z + ε * (r ^ 2 - ‖z - y‖ ^ 2)

theorem quadraticBarrier_smooth (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y : Ambient d) (ε : ℝ) :
    ContDiff ℝ ∞ (quadraticBarrier d v r y ε) := by
  have hq : ContDiff ℝ ∞ (fun z : Ambient d => ‖z - y‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact hv.add (contDiff_const.mul (contDiff_const.sub hq))

theorem squaredDistance_hasFDerivAt (d : ℕ) (y x : Ambient d) :
    HasFDerivAt (fun z : Ambient d => ‖z - y‖ ^ 2) (2 • innerSL ℝ (x - y)) x := by
  have h := ((hasFDerivAt_id x).sub_const y).norm_sq
  convert! h using 1 <;> simp only [id_eq, ContinuousLinearMap.comp_id]

theorem quadraticBarrier_hasFDerivAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y : Ambient d) (ε : ℝ) (x : Ambient d) :
    HasFDerivAt (quadraticBarrier d v r y ε)
      (fderiv ℝ v x - (2 * ε) • innerSL ℝ (x - y)) x := by
  have hq := squaredDistance_hasFDerivAt d y x
  have hb := (hv.differentiable (by simp) x).hasFDerivAt.add
    (((hasFDerivAt_const (r ^ 2) x).sub hq).const_mul ε)
  convert hb using 1 <;> ext a <;> simp [quadraticBarrier] <;> ring

theorem quadraticBarrier_gradient (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y : Ambient d) (ε : ℝ) (x : Ambient d) :
    gradient (quadraticBarrier d v r y ε) x = gradient v x - (2 * ε) • (x - y) := by
  apply (InnerProductSpace.toDual ℝ (Ambient d)).injective
  rw [toDual_gradient, map_sub, map_smul, toDual_gradient]
  exact (quadraticBarrier_hasFDerivAt d v hv r y ε x).fderiv

theorem quadraticBarrier_hessian (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y : Ambient d) (ε : ℝ) (x : Ambient d) :
    rawHessian (quadraticBarrier d v r y ε) x =
      rawHessian v x - (2 * ε) • ContinuousLinearMap.id ℝ (Ambient d) := by
  have heq : gradient (quadraticBarrier d v r y ε) =
      (fun z => gradient v z - (2 * ε) • (z - y)) := by
    funext z
    exact quadraticBarrier_gradient d v hv r y ε z
  rw [rawHessian, heq]
  have hh := ((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt.sub
    (((hasFDerivAt_id x).sub_const y).const_smul (2 * ε))
  have heq' : (gradient v - (2 * ε) • (fun z : Ambient d => id z - y)) =
      (fun z => gradient v z - (2 * ε) • (z - y)) := by
    funext z
    rfl
  rw [heq'] at hh
  exact hh.fderiv

theorem quadraticBarrier_trace (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (y : Ambient d) (ε : ℝ) (x : Ambient d) :
    hessianTrace (quadraticBarrier d v r y ε) x = hessianTrace v x - 2 * ε * (d : ℝ) := by
  rw [hessianTrace, quadraticBarrier_hessian d v hv r y ε x]
  change (LinearMap.trace ℝ (Ambient d))
    ((rawHessian v x).toLinearMap - (2 * ε) • LinearMap.id) =
      (LinearMap.trace ℝ (Ambient d)) (rawHessian v x).toLinearMap - 2 * ε * (d : ℝ)
  rw [map_sub, map_smul]
  have hid : (LinearMap.trace ℝ (Ambient d)) LinearMap.id = (d : ℝ) := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [LinearMap.id_apply, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one, one_pow]
    simp
  rw [hid]
  rfl

theorem quadraticBarrier_eq_on_sphere (d : ℕ) (v : Ambient d → ℝ)
    (r : ℝ) (y : Ambient d) (ε : ℝ) (x : Ambient d) (hx : x ∈ Metric.sphere y r) :
    quadraticBarrier d v r y ε x = v x := by
  have hn : ‖x - y‖ = r := by simpa only [dist_eq_norm] using Metric.mem_sphere.mp hx
  simp [quadraticBarrier, hn]

end HarmonicMeasure.Contact


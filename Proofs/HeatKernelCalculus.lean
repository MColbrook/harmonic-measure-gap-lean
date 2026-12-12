module

public import EuclideanHeatKernel

@[expose] public section


/-! Actual spatial Hessian and time heat equation for the same normalized
Euclidean kernel. The time derivative reuses the attributed PDEFoundation
proof, and the Hessian is obtained from the literal gradient map. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Heat

theorem kernel_hessian (d : ℕ) (t : ℝ) (x : Ambient d) :
    rawHessian (kernel d t) x=
      (-(1/(2*t))*kernel d t x) • ContinuousLinearMap.id ℝ (Ambient d)+
        (((1/(2*t))^2*kernel d t x) • innerSL ℝ x).smulRight x := by
  have hG := ((kernel_hasFDerivAt d t x).const_mul (-(1/(2*t)))).smul (hasFDerivAt_id x)
  have heq : gradient (kernel d t)=(fun y => (-(1/(2*t))*kernel d t y) • y) :=
    funext (kernel_gradient d t)
  rw [rawHessian,heq]
  change fderiv ℝ ((fun y => -(1/(2*t))*kernel d t y) • id) x=_
  rw [hG.fderiv]
  have hc : (-(1/(2*t)))*(-(1/(2*t))*kernel d t x)=(1/(2*t))^2*kernel d t x := by ring
  simp only [smul_smul,id_eq,smul_eq_mul,hc]

theorem kernel_trace (d : ℕ) (t : ℝ) (x : Ambient d) :
    hessianTrace (kernel d t) x=
      (-(d : ℝ)/(2*t)+‖x‖^2/(4*t^2))*kernel d t x := by
  unfold hessianTrace
  rw [kernel_hessian]
  change LinearMap.trace ℝ (Ambient d)
    ((-(1/(2*t))*kernel d t x) • LinearMap.id+
      (((1/(2*t))^2*kernel d t x) • innerSL ℝ x).toLinearMap.smulRight x)=_
  rw [map_add,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight]
  simp only [Ambient,finrank_euclideanSpace_fin,smul_eq_mul,ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.smul_apply,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  by_cases ht : t=0
  · simp [ht]
  · field_simp
    <;> ring

theorem kernel_hasDerivAt_time (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    HasDerivAt (fun s => kernel d s x)
      ((-(d : ℝ)/(2*t)+‖x‖^2/(4*t^2))*kernel d t x) t := by
  -- Direct adaptation of PDEFoundation.GaussianDeriv.hasDerivAt_heatKernel_s,
  -- Apache-2.0, Scott Armstrong et al., revision1e29da02bcc6e3c2359a5b8e0559e76d02ec4002.
  have hb : (4*Real.pi*t)≠0 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 4*Real.pi*s) (4*Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (4*Real.pi)
  have h2 := h1.rpow_const (p := -(d : ℝ)/2) (Or.inl hb)
  have h3 : HasDerivAt (fun s : ℝ => -‖x‖^2/(4*s)) (‖x‖^2/(4*t^2)) t := by
    have hh := (hasDerivAt_inv ht.ne').const_mul (-‖x‖^2/4)
    refine hh.congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · field_simp
    · exact Filter.Eventually.of_forall fun s => by field_simp
  have h4 := h2.fun_mul h3.exp
  refine h4.congr_deriv ?_
  unfold kernel
  rw [Real.rpow_sub_one hb]
  field_simp

/-- The actual trace of the actual Hessian is exactly the actual time
 derivative. This is the paper's exp(tΔ), with covariance 2t. -/
theorem kernel_heat_equation (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    HasDerivAt (fun s => kernel d s x) (hessianTrace (kernel d t) x) t := by
  rw [kernel_trace]
  exact kernel_hasDerivAt_time d ht x

theorem kernel_joint_contDiffAt (d : ℕ) (p : ℝ × Ambient d) (ht : 0<p.1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Ambient d => kernel d q.1 q.2) p := by
  unfold kernel
  have hq : ContDiff ℝ ∞ (fun q : ℝ × Ambient d => ‖q.2‖^2) := contDiff_snd.norm_sq (𝕜 := ℝ)
  have hp : ContDiffAt ℝ ∞ (fun q : ℝ × Ambient d => 4*Real.pi*q.1) p :=
    (contDiff_const.mul contDiff_fst).contDiffAt
  exact (hp.rpow_const_of_ne (by positivity)).mul
    (hq.neg.contDiffAt.div (contDiff_const.mul contDiff_fst).contDiffAt (by positivity)).exp

end HarmonicMeasure.Heat

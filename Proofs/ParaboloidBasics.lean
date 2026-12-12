module

public import HarmonicMeasure.ContactGeometry.ContactMaximum

@[expose] public section


/-! Actual supporting-paraboloid maxima and differential expressions.
Boundedness gives a genuine attained global maximum; every derivative and
Hessian below is that of the literal quadratic penalization. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

def parabolaValue (d : ℕ) (v : Ambient d → ℝ) (α : ℝ) (p x : Ambient d) : ℝ :=
  v x-(α/2)*‖x-p‖^2

theorem parabolaValue_contDiff (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (α : ℝ) (p : Ambient d) : ContDiff ℝ ∞ (parabolaValue d v α p) := by
  exact hv.sub (contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ)))

theorem exists_parabola_maximizer (d : ℕ) (v : Ambient d → ℝ) (hv : Continuous v)
    (P : ℝ) (hP : 0≤P) (hlo : ∀ x,0≤v x) (hhi : ∀ x,v x≤P)
    {α : ℝ} (hα : 0<α) (p : Ambient d) :
    ∃ x : Ambient d,IsMaxOn (parabolaValue d v α p) univ x := by
  let R : ℝ := Real.sqrt (2*P/α+1)
  have harg : 0<2*P/α+1 := by positivity
  have hR : 0<R := Real.sqrt_pos.mpr harg
  have hRsq : R^2=2*P/α+1 := Real.sq_sqrt harg.le
  have hc : Continuous (parabolaValue d v α p) := by unfold parabolaValue;fun_prop
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall p R).exists_isMaxOn
    ⟨p,Metric.mem_closedBall_self hR.le⟩ hc.continuousOn
  refine ⟨x,?_⟩
  intro y _
  by_cases hy : y∈Metric.closedBall p R
  · exact hm hy
  · have hyR : R<‖y-p‖ := by
      change ¬dist y p≤R at hy
      simpa only [dist_eq_norm] using lt_of_not_ge hy
    have hsq : R^2<‖y-p‖^2 := by nlinarith [norm_nonneg (y-p)]
    have hmul := mul_lt_mul_of_pos_left hsq (half_pos hα)
    rw [hRsq] at hmul
    have halg : (α/2)*(2*P/α+1)=P+α/2 := by field_simp <;> ring
    rw [halg] at hmul
    calc
      parabolaValue d v α p y≤P-(α/2)*‖y-p‖^2 := sub_le_sub_right (hhi y) _
      _≤0 := by linarith
      _≤v p := hlo p
      _=parabolaValue d v α p p := by simp only [parabolaValue,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ)≠0),mul_zero,sub_zero]
      _≤parabolaValue d v α p x := hm (Metric.mem_closedBall_self hR.le)

theorem parabolaValue_gradient (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (α : ℝ) (p x : Ambient d) :
    gradient (parabolaValue d v α p) x=gradient v x-α • (x-p) := by
  have hq : HasFDerivAt (fun y : Ambient d => ‖y-p‖^2) ((2 : ℝ) • innerSL ℝ (x-p)) x := by
    simpa only [two_smul,ContinuousLinearMap.comp_id,id_eq] using ((hasFDerivAt_id x).sub_const p).norm_sq
  have hd : HasFDerivAt (parabolaValue d v α p)
      (fderiv ℝ v x-(α/2) • ((2 : ℝ) • innerSL ℝ (x-p))) x := by
    exact ((hv.differentiable (by simp) x).hasFDerivAt).sub (hq.const_smul (α/2))
  have hinner : (InnerProductSpace.toDual ℝ (Ambient d)).symm (innerSL ℝ (x-p))=x-p := by
    exact (InnerProductSpace.toDual ℝ (Ambient d)).symm_apply_apply (x-p)
  unfold gradient
  rw [hd.fderiv,map_sub,map_smul,map_smul,hinner,smul_smul]
  rw [show (α/2)*(2 : ℝ)=α by ring]

theorem parabolaValue_rawHessian (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v)
    (α : ℝ) (p x : Ambient d) :
    rawHessian (parabolaValue d v α p) x=rawHessian v x-α • (1 : Ambient d →L[ℝ] Ambient d) := by
  have heq : gradient (parabolaValue d v α p)=(fun y => gradient v y-α • (y-p)) :=
    funext (parabolaValue_gradient d v hv α p)
  unfold rawHessian
  rw [heq]
  exact (((smooth_gradient d v hv).differentiable (by simp) x).hasFDerivAt.sub
    (((hasFDerivAt_id x).sub_const p).const_smul α)).fderiv

end HarmonicMeasure.Contact

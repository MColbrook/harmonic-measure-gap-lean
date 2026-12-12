module

public import DeterminantRemainder
public import ParaboloidOpeningBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-! Absolute integrability of the literal determinant-trace remainder. The
quadratic bound is uniform on compact spatial sets at each fixed smooth v. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace Matrix
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace Interval
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 200000

 theorem hessian_determinant_remainder_uniform (d : ℕ)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (K : Set (Ambient d)) (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈K,∀ α : ℝ,1≤α →
      |1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α|≤C/α^2 := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let T : (Ambient d →L[ℝ] Ambient d) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  let M := fun x => T (rawHessian v x)
  have hM : Continuous M := T.continuous_of_finiteDimensional.comp (smooth_rawHessian_continuous d v hv)
  obtain ⟨C,hC,hBound⟩ := matrix_det_quadratic_remainder_uniform d M hM K hK
  refine ⟨C,hC,?_⟩
  intro x hx α hα
  have hαp : 0<α := zero_lt_one.trans_le hα
  have hu : |-(α⁻¹)|≤1 := by
    rw [abs_neg,abs_of_nonneg (inv_nonneg.mpr hαp.le)]
    exact inv_le_one_of_one_le₀ hα
  have h := hBound x hx (-(α⁻¹)) hu
  have hMatrix : 1+(-(α⁻¹)) • M x=LinearMap.toMatrix b b
      (1-α⁻¹ • (rawHessian v x).toLinearMap) := by
    change 1+(-(α⁻¹)) • LinearMap.toMatrix b b (rawHessian v x).toLinearMap=
      LinearMap.toMatrix b b (1-α⁻¹ • (rawHessian v x).toLinearMap)
    rw [map_sub,map_smul,LinearMap.toMatrix_one]
    rw [neg_smul,sub_eq_add_neg]
  have hDet : (1+(-(α⁻¹)) • M x).det=(1-α⁻¹ • rawHessian v x).det := by
    calc
      _ = (LinearMap.toMatrix b b (1-α⁻¹ • (rawHessian v x).toLinearMap)).det :=
        congrArg Matrix.det hMatrix
      _ = _ := LinearMap.det_toMatrix b (1-α⁻¹ • (rawHessian v x).toLinearMap)
  have hTrace : (M x).trace=hessianTrace v x := by
    dsimp only [M,T,LinearMap.comp_apply,LinearEquiv.coe_coe,ContinuousLinearMap.coeLM_apply]
    exact (LinearMap.trace_eq_matrix_trace ℝ b (rawHessian v x).toLinearMap).symm
  rw [hDet,hTrace] at h
  have hAbs : |1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α|=
      |(1-α⁻¹ • rawHessian v x).det-1-hessianTrace v x*(-(α⁻¹))| := by
    rw [show 1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α=
      -((1-α⁻¹ • rawHessian v x).det-1-hessianTrace v x*(-(α⁻¹))) by ring,abs_neg]
  rw [hAbs]
  convert h using 1 <;> ring

 theorem hessian_determinant_remainder_measurable (d : ℕ)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) :
    Measurable (fun p : ℝ × Ambient d =>
      1-(1-p.1⁻¹ • rawHessian v p.2).det-hessianTrace v p.2/p.1) := by
  exact (measurable_const.sub (ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_const.sub (measurable_fst.inv.smul
      ((smooth_rawHessian_continuous d v hv).measurable.comp measurable_snd))))).sub
    (((smooth_hessianTrace_continuous d v hv).measurable.comp measurable_snd).div measurable_fst)

 theorem integrableOn_hessian_determinant_remainder (d : ℕ)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (x : Ambient d)
    {L : ℝ} (hL : 1≤L) :
    IntegrableOn (fun α : ℝ =>
      1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α) (Ioi L) := by
  obtain ⟨C,hC,hBound⟩ := hessian_determinant_remainder_uniform d v hv {x} isCompact_singleton
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ)< -1) hLp).const_mul C
  have hA : Measurable (fun α : ℝ => (1 : Ambient d →L[ℝ] Ambient d)-α⁻¹ • rawHessian v x) :=
    measurable_const.sub (measurable_id.inv.smul measurable_const)
  have hD : Measurable (fun α : ℝ => (1-α⁻¹ • rawHessian v x).det) :=
    ContinuousLinearMap.continuous_det.measurable.comp hA
  have hm : Measurable (fun α : ℝ => 1-(1-α⁻¹ • rawHessian v x).det-hessianTrace v x/α) :=
    (measurable_const.sub hD).sub (measurable_const.div measurable_id)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
  rw [Real.norm_eq_abs]
  have hb := hBound x (mem_singleton x) α (hL.trans hα.le)
  have hαp : 0<α := hLp.trans hα
  simpa only [Real.rpow_neg hαp.le,Real.rpow_two,div_eq_mul_inv] using hb

end HarmonicMeasure.Contact

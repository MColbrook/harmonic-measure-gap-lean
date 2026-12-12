module

public import AnnularRescaling

@[expose] public section


/-! Local versions: zero-time harmonic limits need be smooth only on
a neighborhood of the annulus, not globally across the source set. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact

theorem annularRescale_gradient_at (d : ℕ) (u : Ambient d → ℝ)
    (c x : Ambient d) (R α : ℝ)
    (hu : DifferentiableAt ℝ u (R⁻¹ • (x-c))) :
    gradient (annularRescale d u c R α) x=
      (α/R) • gradient u (R⁻¹ • (x-c)) := by
  have hφ : HasFDerivAt (fun y : Ambient d => R⁻¹ • (y-c))
      (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient d)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul R⁻¹
  have hD := (hu.hasFDerivAt.comp x hφ).const_mul α
  dsimp only [Function.comp_def,Pi.smul_apply] at hD
  have he : α • (fderiv ℝ u (R⁻¹ • (x-c))).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient d))=
      (α/R) • fderiv ℝ u (R⁻¹ • (x-c)) := by
    ext y
    simp [div_eq_mul_inv,mul_assoc]
  change (InnerProductSpace.toDual ℝ (Ambient d)).symm
    (fderiv ℝ (fun y => α*u (R⁻¹ • (y-c))) x)=_
  rw [hD.fderiv,he,map_smul]
  rfl

theorem annularRescale_rawHessian_at (d : ℕ) (u : Ambient d → ℝ)
    (c x : Ambient d) (R α : ℝ)
    (hu : ContDiffAt ℝ 2 u (R⁻¹ • (x-c))) :
    rawHessian (annularRescale d u c R α) x=
      (α/R^2) • rawHessian u (R⁻¹ • (x-c)) := by
  have hG : ContDiffAt ℝ 1 (gradient u) (R⁻¹ • (x-c)) := by
    change ContDiffAt ℝ 1 (fun y => (InnerProductSpace.toDual ℝ (Ambient d)).symm (fderiv ℝ u y)) _
    exact (InnerProductSpace.toDual ℝ (Ambient d)).symm.contDiff.contDiffAt.comp _
      (hu.fderiv_right (by norm_num))
  have hφ : HasFDerivAt (fun y : Ambient d => R⁻¹ • (y-c))
      (R⁻¹ • ContinuousLinearMap.id ℝ (Ambient d)) x :=
    ((hasFDerivAt_id x).sub_const c).const_smul R⁻¹
  have hNear : ∀ᶠ y in 𝓝 x,ContDiffAt ℝ 2 u (R⁻¹ • (y-c)) :=
    hφ.continuousAt.tendsto.eventually (hu.eventually (by norm_num))
  have heq : gradient (annularRescale d u c R α)=ᶠ[𝓝 x]
      fun y => (α/R) • gradient u (R⁻¹ • (y-c)) := by
    filter_upwards [hNear] with y hy
    exact annularRescale_gradient_at d u c y R α (hy.differentiableAt (by norm_num))
  have hD := (hG.differentiableAt (by norm_num)).hasFDerivAt.comp x hφ
  have hDs := hD.const_smul (α/R)
  change HasFDerivAt (fun y : Ambient d => (α/R) • gradient u (R⁻¹ • (y-c))) _ x at hDs
  unfold rawHessian
  rw [heq.fderiv_eq,hDs.fderiv]
  ext y
  simp [div_eq_mul_inv,pow_two,smul_smul,mul_assoc]

theorem annularRescale_energyWeight_at (d : ℕ) (u : Ambient d → ℝ)
    (c x : Ambient d) (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hu : DifferentiableAt ℝ u (R⁻¹ • (x-c))) :
    energyWeight (annularRescale d u c R α) x=
      (α/R^2)*energyWeight u (R⁻¹ • (x-c)) := by
  rw [energyWeight,pointWeight,annularRescale_gradient_at d u c x R α hu]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hα hR)]
  unfold annularRescale energyWeight pointWeight
  field_simp

theorem annularRescale_hessian_energy_at (d : ℕ) (u : Ambient d → ℝ)
    (c x : Ambient d) (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hu : ContDiffAt ℝ 2 u (R⁻¹ • (x-c))) :
    ‖rawHessian (annularRescale d u c R α) x‖+
      energyWeight (annularRescale d u c R α) x=
      (α/R^2)*(‖rawHessian u (R⁻¹ • (x-c))‖+energyWeight u (R⁻¹ • (x-c))) := by
  rw [annularRescale_rawHessian_at d u c x R α hu,
    annularRescale_energyWeight_at d u c x R α hR hα (hu.differentiableAt (by norm_num)),
    norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hα (sq_pos_of_pos hR))]
  ring

end HarmonicMeasure.Contact

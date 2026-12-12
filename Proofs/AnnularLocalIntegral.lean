module

public import AnnularIntegral
public import AnnularLocalRescale

@[expose] public section


/-! Literal annular mass-factor transport requiring C2 only on an open
neighborhood of the reference annulus. This retains the zero-time domain. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact

theorem local_annularRescale_hessian_energy (d : ℕ) (u : Ambient d → ℝ)
    (U A : Set (Ambient d)) (hU : IsOpen U) (hAU : A⊆U) (hu : ContDiffOn ℝ 2 u U)
    (c : Ambient d) (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (y : Ambient d) (hy : y∈A) :
    ‖rawHessian (annularRescale d u c R α) (c+R • y)‖+
      energyWeight (annularRescale d u c R α) (c+R • y)=
      (α/R^2)*(‖rawHessian u y‖+energyWeight u y) := by
  have he : R⁻¹ • (c+R • y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  have hj : ContDiffAt ℝ 2 u (R⁻¹ • (c+R • y-c)) := by
    rw [he]
    exact (hu y (hAU hy)).contDiffAt (hU.mem_nhds (hAU hy))
  simpa only [he] using annularRescale_hessian_energy_at d u c (c+R • y) R α hR hα hj

theorem local_annularRescale_integral_hessian_energy (d : ℕ) (u : Ambient d → ℝ)
    (U A : Set (Ambient d)) (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A⊆U)
    (hu : ContDiffOn ℝ 2 u U) (c : Ambient d) (R α : ℝ) (hR : 0<R) (hα : 0<α) :
    (∫ x in (fun y => c+R • y) '' A,
      ‖rawHessian (annularRescale d u c R α) x‖+energyWeight (annularRescale d u c R α) x)=
      (α*R^d/R^2)*(∫ y in A,‖rawHessian u y‖+energyWeight u y) := by
  rw [affine_annular_integral d _ c R hR A]
  have hi := setIntegral_congr_fun (μ := (volume : Measure (Ambient d))) hA (fun y hy =>
    local_annularRescale_hessian_energy d u U A hU hAU hu c R α hR hα y hy)
  rw [hi,integral_const_mul]
  ring

theorem local_annularRescale_mass_factor (d : ℕ) (hd : 2≤d) (u : Ambient d → ℝ)
    (U A : Set (Ambient d)) (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A⊆U)
    (hu : ContDiffOn ℝ 2 u U) (c : Ambient d) (R p : ℝ) (hR : 0<R) (hp : 0<p) :
    (∫ x in (fun y => c+R • y) '' A,
      ‖rawHessian (annularRescale d u c R (p/R^(d-2))) x‖+
        energyWeight (annularRescale d u c R (p/R^(d-2))) x)=
      p*(∫ y in A,‖rawHessian u y‖+energyWeight u y) := by
  rw [local_annularRescale_integral_hessian_energy d u U A hU hA hAU hu c R (p/R^(d-2)) hR
    (div_pos hp (pow_pos hR _))]
  have he : R^d=R^(d-2)*R^2 := by rw [←pow_add,Nat.sub_add_cancel hd]
  rw [he]
  field_simp

theorem local_annularRescale_hessian_energy_integrableOn (d : ℕ) (u : Ambient d → ℝ)
    (U A : Set (Ambient d)) (hU : IsOpen U) (hA : MeasurableSet A) (hAU : A⊆U)
    (hu : ContDiffOn ℝ 2 u U) (c : Ambient d) (R α : ℝ) (hR : 0<R) (hα : 0<α)
    (hi : IntegrableOn (fun y => ‖rawHessian u y‖+energyWeight u y) A volume) :
    IntegrableOn (fun x => ‖rawHessian (annularRescale d u c R α) x‖+
      energyWeight (annularRescale d u c R α) x) ((fun y => c+R • y) '' A) volume := by
  have hD (x : Ambient d) : HasFDerivAt (fun y : Ambient d => c+R • y)
      (R • ContinuousLinearMap.id ℝ (Ambient d)) x :=
    ((hasFDerivAt_id x).const_smul R).const_add c
  have hinj : Function.Injective (fun y : Ambient d => c+R • y) := by
    intro x y he
    have hh := congrArg (fun z : Ambient d => R⁻¹ • z) (add_left_cancel he)
    simpa only [smul_smul,inv_mul_cancel₀ hR.ne',one_smul] using hh
  apply (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hA
    (fun x _ => (hD x).hasFDerivWithinAt) hinj.injOn _).mpr
  apply (hi.const_mul (|(R • ContinuousLinearMap.id ℝ (Ambient d)).det| * (α/R^2))).congr
  filter_upwards [ae_restrict_mem hA] with y hy
  rw [local_annularRescale_hessian_energy d u U A hU hAU hu c R α hR hα y hy]
  simp only [smul_eq_mul,Pi.mul_apply]
  ring

end HarmonicMeasure.Contact

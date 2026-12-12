module

public import AnnularRescaling
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section


/-! Exact Lebesgue transport on literal affine annular regions. The
integrability assertion is established before using a numerical integral. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact

theorem affine_annular_integral (d : ℕ) (f : Ambient d → ℝ)
    (c : Ambient d) (R : ℝ) (hR : 0<R) (A : Set (Ambient d)) :
    (∫ x in (fun y => c+R • y) '' A,f x)=
      R^d*(∫ y in A,f (c+R • y)) := by
  have ht := (measurePreserving_add_left (volume : Measure (Ambient d)) c).setIntegral_image_emb
    (MeasurableEquiv.addLeft c).measurableEmbedding f (R • A)
  have he : (fun y => c+R • y) '' A=(fun z => c+z) '' (R • A) := by
    rw [←image_image]
    rfl
  rw [he,ht]
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Ambient d))
    (fun z => f (c+z)) A hR
  have hd : Module.finrank ℝ (Ambient d)=d := by simp [Ambient]
  rw [hd,smul_eq_mul] at hs
  rw [hs]
  field_simp

theorem annularRescale_integral_hessian_energy (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c : Ambient d) (R α : ℝ)
    (hR : 0<R) (hα : 0<α) (A : Set (Ambient d)) :
    (∫ x in (fun y => c+R • y) '' A,
      ‖rawHessian (annularRescale d u c R α) x‖+energyWeight (annularRescale d u c R α) x)=
      (α*R^d/R^2)*(∫ y in A,‖rawHessian u y‖+energyWeight u y) := by
  rw [affine_annular_integral d _ c R hR A]
  have he (y : Ambient d) : R⁻¹ • (c+R • y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  simp_rw [annularRescale_hessian_energy d u hu c _ R α hR hα,he]
  rw [integral_const_mul]
  ring

theorem annularRescale_mass_factor (d : ℕ) (hd : 2≤d) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c : Ambient d) (R p : ℝ)
    (hR : 0<R) (hp : 0<p) (A : Set (Ambient d)) :
    (∫ x in (fun y => c+R • y) '' A,
      ‖rawHessian (annularRescale d u c R (p/R^(d-2))) x‖+
        energyWeight (annularRescale d u c R (p/R^(d-2))) x)=
      p*(∫ y in A,‖rawHessian u y‖+energyWeight u y) := by
  rw [annularRescale_integral_hessian_energy d u hu c R (p/R^(d-2)) hR
    (div_pos hp (pow_pos hR _)) A]
  have he : R^d=R^(d-2)*R^2 := by rw [←pow_add,Nat.sub_add_cancel hd]
  rw [he]
  field_simp

theorem annularRescale_hessian_energy_integrableOn (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c : Ambient d) (R α : ℝ)
    (hR : 0<R) (hα : 0<α) (A : Set (Ambient d)) (hA : MeasurableSet A)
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
  have he (y : Ambient d) : R⁻¹ • (c+R • y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  apply (hi.const_mul (|(R • ContinuousLinearMap.id ℝ (Ambient d)).det| * (α/R^2))).congr
  filter_upwards [ae_restrict_mem hA] with y hy
  rw [annularRescale_hessian_energy d u hu c (c+R • y) R α hR hα,he]
  simp only [smul_eq_mul,Pi.mul_apply]
  ring

end HarmonicMeasure.Contact

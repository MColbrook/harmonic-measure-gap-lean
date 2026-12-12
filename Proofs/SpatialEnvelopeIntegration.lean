module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section


/-! Signed spatial Fubini with an actual norm-integrability proof.
A common negative bound and a common section integral bound control both
parts of a signed integrand. No default nonintegrable Bochner value is used. -/
noncomputable section
open Set Filter MeasureTheory
namespace HarmonicMeasure.Contact

theorem unit_radius_const_integral (C : ℝ) :
    (∫ r : ℝ, C ∂(volume.restrict (Ioc (0 : ℝ) 1)))=C := by
  calc
    _ = ∫ r in (0 : ℝ)..1, C := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = C := by simp

theorem unit_radius_norm_integral_le (F : ℝ → ℝ) (C U : ℝ) (hC : 0≤C)
    (hF : Integrable F (volume.restrict (Ioc (0 : ℝ) 1)))
    (hLower : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), -C≤F r)
    (hUpper : (∫ r, F r ∂(volume.restrict (Ioc (0 : ℝ) 1)))≤U) :
    (∫ r, ‖F r‖ ∂(volume.restrict (Ioc (0 : ℝ) 1)))≤U+2*C := by
  have hConst : Integrable (fun _ : ℝ => 2*C) (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => 2*C) volume 0 1).1
  have hPoint : ∀ᵐ r ∂(volume.restrict (Ioc (0 : ℝ) 1)), ‖F r‖≤F r+2*C := by
    filter_upwards [hLower] with r hr
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h := integral_mono_ae hF.norm (hF.add hConst) hPoint
  change (∫ r, ‖F r‖ ∂(volume.restrict (Ioc (0 : ℝ) 1)))≤
    (∫ r, F r+2*C ∂(volume.restrict (Ioc (0 : ℝ) 1))) at h
  rw [integral_add hF hConst,unit_radius_const_integral] at h
  linarith

theorem spatial_integrable_and_budget_of_sections {d : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ : Continuous ψ) (hψI : Integrable ψ volume) (hψ0 : ∀ y, 0≤ψ y)
    (hF : AEStronglyMeasurable F ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume))
    (hFI : ∀ y, Integrable (fun r => F (r,y)) (volume.restrict (Ioc (0 : ℝ) 1)))
    (C U : ℝ) (hC : 0≤C)
    (hLower : ∀ y, ψ y≠0 → ∀ r∈Ioo (0 : ℝ) 1, -C≤F (r,y))
    (hUpper : ∀ y, (∫ r, F (r,y) ∂(volume.restrict (Ioc (0 : ℝ) 1)))≤U) :
    Integrable (fun p => ψ p.2*F p) ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) ∧
      (∫ p, ψ p.2*F p ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod volume))≤U*(∫ y, ψ y) := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p => ψ p.2*F p
  have hg : AEStronglyMeasurable g (μ.prod volume) :=
    (hψ.comp continuous_snd).aestronglyMeasurable.mul hF
  have hSec (y : EuclideanSpace ℝ (Fin d)) : Integrable (fun r => g (r,y)) μ :=
    (hFI y).const_mul (ψ y)
  have hNormBound (y : EuclideanSpace ℝ (Fin d)) :
      (∫ r, ‖g (r,y)‖ ∂μ)≤ψ y*(U+2*C) := by
    by_cases hψz : ψ y=0
    · simp [g,hψz]
    have hne : ∀ᵐ r : ℝ ∂μ, r≠1 := ae_restrict_of_ae (by simp [ae_iff])
    have hLowerAE : ∀ᵐ r : ℝ ∂μ, -C≤F (r,y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,hne] with r hr hrne
      exact hLower y hψz r ⟨hr.1,lt_of_le_of_ne hr.2 hrne⟩
    have hN := unit_radius_norm_integral_le (fun r => F (r,y)) C U hC (hFI y) hLowerAE (hUpper y)
    have hEq : (∫ r, ‖g (r,y)‖ ∂μ)=ψ y*(∫ r, ‖F (r,y)‖ ∂μ) := by
      simp only [g,norm_mul,Real.norm_eq_abs,abs_of_nonneg (hψ0 y),integral_const_mul]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hN (hψ0 y)
  have hNormI : Integrable (fun y => ∫ r, ‖g (r,y)‖ ∂μ) volume := by
    apply (hψI.mul_const (U+2*C)).mono' hg.norm.prod_swap.integral_prod_right'
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun r => norm_nonneg _))]
    exact hNormBound y
  have hInt : Integrable g (μ.prod volume) :=
    (integrable_prod_iff' hg).mpr ⟨Eventually.of_forall hSec,hNormI⟩
  refine ⟨hInt,?_⟩
  change (∫ p, g p ∂μ.prod volume)≤_
  rw [integral_prod_symm g hInt]
  have hPoint : ∀ y, (∫ r, g (r,y) ∂μ)≤ψ y*U := by
    intro y
    change (∫ r, ψ y*F (r,y) ∂μ)≤_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hUpper y) (hψ0 y)
  have h := integral_mono_ae hInt.integral_prod_right (hψI.mul_const U) (Eventually.of_forall hPoint)
  calc
    _ ≤ ∫ y, ψ y*U := h
    _ = U*(∫ y, ψ y) := by rw [integral_mul_const];ring

end HarmonicMeasure.Contact

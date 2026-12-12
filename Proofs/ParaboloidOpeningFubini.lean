module

public import ParaboloidOpeningMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-! Genuine finite-opening/spatial Fubini, with joint integrability derived
from the actual bounded defect and compact test. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem paraboloid_opening_prod_integrable (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) {a : ℝ} (ha : 0<a) (T : ℝ) :
    Integrable (fun p : ℝ × Ambient d => ψ p.2*paraboloidDefect d v p.1 p.2)
      ((volume.restrict (Icc a T)).prod volume) := by
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Icc a T) := continuous_const.integrableOn_Icc
  have hψi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hcψ
  have hmajor := hOne.mul_prod hψi.abs
  have hm : Measurable (fun p : ℝ × Ambient d => ψ p.2*paraboloidDefect d v p.1 p.2) :=
    (hψ.continuous.measurable.comp measurable_snd).mul (paraboloidDefect_joint_measurable d hd v hv hpos)
  apply hmajor.mono' hm.aestronglyMeasurable
  have hα : ∀ᵐ p : ℝ × Ambient d ∂(volume.restrict (Icc a T)).prod volume,p.1∈Icc a T := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
    exact ae_of_all _ (fun _ => hα)
  filter_upwards [hα] with p hp
  obtain ⟨hl,hu⟩ := paraboloidDefect_bounds d hd v hv hf (ha.trans_le hp.1) p.2
  change ‖ψ p.2*paraboloidDefect d v p.1 p.2‖≤1*|ψ p.2|
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans_eq (by ring)

theorem paraboloid_opening_integral_integrable (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) {a : ℝ} (ha : 0<a) (T : ℝ) :
    IntegrableOn (fun α : ℝ => ∫ x,ψ x*paraboloidDefect d v α x) (Icc a T) :=
  (paraboloid_opening_prod_integrable d hd v hv hpos hf ψ hψ hcψ ha T).integral_prod_left

theorem paraboloid_opening_fubini (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x)
    (hf : ∀ x,0≤hessianTrace v x) (ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) {a : ℝ} (ha : 0<a) (T : ℝ) :
    (∫ α in Icc a T,∫ x,ψ x*paraboloidDefect d v α x)=
      ∫ x,ψ x*(∫ α in Icc a T,paraboloidDefect d v α x) := by
  have hi := paraboloid_opening_prod_integrable d hd v hv hpos hf ψ hψ hcψ ha T
  calc
    _ = ∫ x,∫ α in Icc a T,ψ x*paraboloidDefect d v α x := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => integral_const_mul (ψ x) _)

end HarmonicMeasure.Contact

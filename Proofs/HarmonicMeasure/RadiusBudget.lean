module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
The radius-budget principle used in Section 5, including nonsmooth radii.
It reuses Yizheng Zhu's Mathlib theorem bounding the integral of a monotone
function's derivative. No absolute continuity of the envelope is assumed.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace HarmonicMeasure.Contact

theorem radius_budget_of_monotone_linear (F : ℝ → ℝ) (a b C : ℝ) (hab : a≤b)
    (hmono : MonotoneOn (fun r => F r+C*r) (Icc a b)) :
    IntervalIntegrable (deriv F) volume a b ∧
      (∫ r in a..b, deriv F r) ≤ F b-F a := by
  let G : ℝ → ℝ := fun r => F r+C*r
  have hG : MonotoneOn G (uIcc a b) := by simpa only [uIcc_of_le hab] using hmono
  have hne : ∀ᵐ x : ℝ, x ≠ max a b := by simp [ae_iff, measure_singleton]
  have heq : (fun x => deriv G x-C) =ᵐ[volume.restrict (uIoc a b)] deriv F := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (by simp [uIoc])]
    filter_upwards [hG.ae_differentiableWithinAt_of_mem, hne] with x hx hxn hxi
    have hxcc : x ∈ uIcc a b := Ioc_subset_Icc_self hxi
    rw [uIoc, mem_Ioc] at hxi
    have hnhds : uIcc a b ∈ 𝓝 x :=
      Icc_mem_nhds hxi.1 (lt_of_le_of_ne hxi.2 hxn)
    have hdG := (hx hxcc).differentiableAt hnhds |>.hasDerivAt
    have hdF : HasDerivAt F (deriv G x-C) x := by
      convert! hdG.sub ((hasDerivAt_id x).const_mul C) using 1 <;>
        first | (funext r; dsimp [G]; ring) | simp
    exact hdF.deriv.symm
  have hI : IntervalIntegrable (deriv G) volume a b := hG.intervalIntegrable_deriv
  have hC : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  have hIF : IntervalIntegrable (deriv F) volume a b := (hI.sub hC).congr_ae heq
  have hGab : G a≤G b := hG (by simp [hab]) (by simp [hab]) hab
  have hbound := hG.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr hGab)] at hbound
  have heqGlobal : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → deriv F x=deriv G x-C :=
    (ae_restrict_iff' (show MeasurableSet (uIoc a b) by simp [uIoc])).mp heq.symm
  have hIntegral : (∫ r in a..b, deriv F r) =
      (∫ r in a..b, deriv G r)-(b-a)*C := by
    rw [intervalIntegral.integral_congr_ae heqGlobal,
      intervalIntegral.integral_sub hI hC, intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨hIF, ?_⟩
  rw [hIntegral]
  dsimp [G] at hbound
  linarith [hbound.2]

/-- A lower increment bound is enough; jump and singular continuous parts
cannot invalidate the absolutely continuous derivative budget. -/
theorem radius_budget_of_lower_increment (F : ℝ → ℝ) (a b C : ℝ) (hab : a≤b)
    (hinc : ∀ r₁ ∈ Icc a b, ∀ r₂ ∈ Icc a b, r₁≤r₂ →
      -C*(r₂-r₁)≤F r₂-F r₁) :
    IntervalIntegrable (deriv F) volume a b ∧
      (∫ r in a..b, deriv F r) ≤ F b-F a := by
  apply radius_budget_of_monotone_linear F a b C hab
  intro r₁ h₁ r₂ h₂ hle
  have h := hinc r₁ h₁ r₂ h₂ hle
  linarith


end HarmonicMeasure.Contact

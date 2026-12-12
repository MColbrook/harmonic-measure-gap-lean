module

public import HarmonicMeasure.ScalarCertificate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-!
# Actual integral moments in equation (6.5)

The paper first defines `J_i = integral_0^1 w^i G(t*w) dw`, and subsequently
uses the closed formulas in Lemma 6.1. This module proves that correspondence
for the actual interval integrals, including `t = 0`.

The large-t calculation splits the integral at `g = tau/t`. Below g the
weight is one; above g it is g/w. Mathlib's `intervalIntegral.integral_id`,
`integral_inv_of_pos`, and `integral_const_mul` supply the elementary integral
proofs, and `integral_add_adjacent_intervals` supplies the split. The first two
are from Mathlib's `Analysis/SpecialFunctions/Integrals/Basic.lean`, credited
to Benjamin Davidson. The Mathlib Community and exact dependency revision are
recorded in the project attribution.

This verifies an integral-to-closed-form bridge for the scalar expression.
It does not prove the paper's harmonic-measure analytic arguments.
-/

noncomputable section

open Set MeasureTheory intervalIntegral

namespace HarmonicMeasure.Scalar

/-- The actual zeroth integral moment used in equation (6.5). -/
def moment0 (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..1, weight (t*w)

/-- The actual first integral moment used in equation (6.5). -/
def moment1 (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..1, w*weight (t*w)

private theorem weight_mul_lower {t g w : ℝ} (ht : 0 < t)
    (hgt : t*g = tau) (hw : w ≤ g) : weight (t*w) = 1 := by
  have htw : t*w ≤ tau := by
    calc
      t*w ≤ t*g := mul_le_mul_of_nonneg_left hw ht.le
      _ = tau := hgt
  simp only [weight, ite_eq_left htw]

private theorem weight_mul_upper {t g w : ℝ} (ht : 0 < t) (hg : 0 < g)
    (hgt : t*g = tau) (hw : g ≤ w) : weight (t*w) = g/w := by
  have hw0 : 0 < w := lt_of_lt_of_le hg hw
  unfold weight
  split_ifs with htw
  · have hle : w ≤ g := by
      by_contra hn
      have hlt : g < w := lt_of_not_ge hn
      have hmul := mul_lt_mul_of_pos_left hlt ht
      linarith [hgt]
    have he : w = g := le_antisymm hle hw
    subst w
    exact (div_self (ne_of_gt hg)).symm
  · rw [← hgt]
    field_simp [ne_of_gt ht, ne_of_gt hw0]
    <;> ring

private theorem moments_small (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ tau) :
    moment0 t = 1 ∧ moment1 t = 1/2 := by
  have hpoint : ∀ w ∈ uIcc (0 : ℝ) 1, weight (t*w) = 1 := by
    intro w hw
    have hw' : w ∈ Icc (0 : ℝ) 1 := by simpa using hw
    have htw : t*w ≤ tau := by
      calc
        t*w ≤ t*1 := mul_le_mul_of_nonneg_left hw'.2 ht0
        _ = t := mul_one t
        _ ≤ tau := ht
    simp only [weight, ite_eq_left htw]
  constructor
  · unfold moment0
    calc
      (∫ w in (0 : ℝ)..1, weight (t*w)) = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        integral_congr hpoint
      _ = 1 := by simp
  · unfold moment1
    calc
      (∫ w in (0 : ℝ)..1, w*weight (t*w)) = ∫ w in (0 : ℝ)..1, w := by
        apply integral_congr
        intro w hw
        change w*weight (t*w) = w
        rw [hpoint w hw, mul_one]
      _ = 1/2 := by norm_num

private theorem moments_large (t : ℝ) (ht : tau < t) :
    moment0 t = weight t*(1-Real.log (weight t)) ∧
      moment1 t = weight t*(1-weight t/2) := by
  have htau : 0 < tau := by norm_num [tau]
  have ht0 : 0 < t := htau.trans ht
  let g : ℝ := tau/t
  have hg : 0 < g := div_pos htau ht0
  have hg1 : g < 1 := (div_lt_one ht0).mpr ht
  have hgt : t*g = tau := by
    dsimp [g]
    field_simp [ne_of_gt ht0]
    <;> ring
  have hweight : weight t = g := by
    rw [weight, ite_eq_right (not_le_of_gt ht)]
  have hlow : ∀ w ∈ uIcc (0 : ℝ) g, weight (t*w) = 1 := by
    intro w hw
    have hw' : w ∈ Icc (0 : ℝ) g := by
      simpa only [uIcc_of_le hg.le] using hw
    exact weight_mul_lower ht0 hgt hw'.2
  have hhigh : ∀ w ∈ uIcc g 1, weight (t*w) = g/w := by
    intro w hw
    have hw' : w ∈ Icc g 1 := by
      simpa only [uIcc_of_le hg1.le] using hw
    exact weight_mul_upper ht0 hg hgt hw'.1
  have hlow1 : ∀ w ∈ uIcc (0 : ℝ) g, w*weight (t*w) = w := by
    intro w hw
    rw [hlow w hw, mul_one]
  have hhigh1 : ∀ w ∈ uIcc g 1, w*weight (t*w) = g := by
    intro w hw
    have hw' : w ∈ Icc g 1 := by
      simpa only [uIcc_of_le hg1.le] using hw
    have hw0 : 0 < w := hg.trans_le hw'.1
    rw [hhigh w hw]
    field_simp [ne_of_gt hw0]
    <;> ring
  have ilow : IntervalIntegrable (fun w : ℝ => weight (t*w)) volume 0 g := by
    apply (intervalIntegrable_const (c := (1 : ℝ))).congr
    intro w hw
    exact (hlow w (uIoc_subset_uIcc hw)).symm
  have iinv : IntervalIntegrable (fun w : ℝ => w⁻¹) volume g 1 := by
    apply intervalIntegrable_inv _ continuousOn_id
    intro w hw
    have hw' : w ∈ Icc g 1 := by
      simpa only [uIcc_of_le hg1.le] using hw
    exact ne_of_gt (hg.trans_le hw'.1)
  have idiv : IntervalIntegrable (fun w : ℝ => g/w) volume g 1 := by
    simpa only [div_eq_mul_inv] using iinv.const_mul g
  have ihigh : IntervalIntegrable (fun w : ℝ => weight (t*w)) volume g 1 := by
    apply idiv.congr
    intro w hw
    exact (hhigh w (uIoc_subset_uIcc hw)).symm
  have ilow1 : IntervalIntegrable (fun w : ℝ => w*weight (t*w)) volume 0 g := by
    apply intervalIntegrable_id.congr
    intro w hw
    exact (hlow1 w (uIoc_subset_uIcc hw)).symm
  have ihigh1 : IntervalIntegrable (fun w : ℝ => w*weight (t*w)) volume g 1 := by
    apply (intervalIntegrable_const (c := g)).congr
    intro w hw
    exact (hhigh1 w (uIoc_subset_uIcc hw)).symm
  have jlow : (∫ w in (0 : ℝ)..g, weight (t*w)) = g := by
    rw [integral_congr hlow]
    simp
  have jhigh : (∫ w in g..1, weight (t*w)) = -g*Real.log g := by
    rw [integral_congr hhigh]
    calc
      (∫ w in g..1, g/w) = g*(∫ w in g..1, w⁻¹) := by
        simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul]
      _ = -g*Real.log g := by
        rw [integral_inv_of_pos hg (by norm_num)]
        simp only [one_div, Real.log_inv]
        ring
  have jlow1 : (∫ w in (0 : ℝ)..g, w*weight (t*w)) = g^2/2 := by
    rw [integral_congr hlow1]
    simp
  have jhigh1 : (∫ w in g..1, w*weight (t*w)) = (1-g)*g := by
    rw [integral_congr hhigh1]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
  constructor
  · unfold moment0
    rw [← integral_add_adjacent_intervals ilow ihigh, jlow, jhigh, hweight]
    ring
  · unfold moment1
    rw [← integral_add_adjacent_intervals ilow1 ihigh1, jlow1, jhigh1, hweight]
    ring

/-- Closed form of the actual zeroth integral moment, for every `t≥0`. -/
theorem moment0_closed (t : ℝ) (ht0 : 0 ≤ t) :
    moment0 t = weight t*(1-Real.log (weight t)) := by
  by_cases ht : t ≤ tau
  · have hw : weight t = 1 := by simp only [weight, ite_eq_left ht]
    simpa only [hw, Real.log_one, sub_zero, mul_one] using (moments_small t ht0 ht).1
  · exact (moments_large t (lt_of_not_ge ht)).1

/-- Closed form of the actual first integral moment, for every `t≥0`. -/
theorem moment1_closed (t : ℝ) (ht0 : 0 ≤ t) :
    moment1 t = weight t*(1-weight t/2) := by
  by_cases ht : t ≤ tau
  · have hw : weight t = 1 := by simp only [weight, ite_eq_left ht]
    calc
      moment1 t = (1 : ℝ)/2 := (moments_small t ht0 ht).2
      _ = weight t*(1-weight t/2) := by rw [hw]; norm_num
  · exact (moments_large t (lt_of_not_ge ht)).2

/-- Equation (6.5) formed with the actual integrals rather than closed moments. -/
def integralCubic (t p : ℝ) : ℝ :=
  (1+p/2)^2*(1-t+p)*weight t +
    (1/2 : ℝ)*p*(2*t-p)*(moment0 t+p*moment1 t/2)

theorem integralCubic_eq_cubic (t p : ℝ) (ht : 0 ≤ t) :
    integralCubic t p = cubic t p := by
  simp only [integralCubic, cubic, moment0_closed t ht, moment1_closed t ht]

/-- The same uniform certificate on the complete domain for the original
integral expression. This does not assert a harmonic-measure dimension bound. -/
theorem integral_cubic_certificate :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ t p : ℝ, t ∈ Icc (0 : ℝ) 2 → -2 ≤ p →
      slope*(p-target*t)+Δ ≤ integralCubic t p := by
  obtain ⟨Δ,hΔ,hbound⟩ := cubic_certificate
  refine ⟨Δ,hΔ,?_⟩
  intro t p ht hp
  rw [integralCubic_eq_cubic t p ht.1]
  exact hbound t p ht hp


end HarmonicMeasure.Scalar

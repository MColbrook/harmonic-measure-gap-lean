module

public import HarmonicMeasure.Relaxation.Minorants
public import HarmonicMeasure.Relaxation.CubicWeight

@[expose] public section


noncomputable section
open Set MeasureTheory intervalIntegral
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

/-- Genuine change of variables in the actual endpoint integral. -/
theorem cubic_integral_substitution (h t : ℝ) :
    (∫ z in (0 : ℝ)..t, (1+h*z/2)*Scalar.weight z) =
      t*(Scalar.moment0 t+(h*t/2)*Scalar.moment1 t) := by
  have hGc : Continuous Scalar.weight := cubicWeight_lipschitz.continuous
  have h0 : Continuous (fun w : ℝ => Scalar.weight (t*w)) := by fun_prop
  have h1 : Continuous (fun w : ℝ => w*Scalar.weight (t*w)) := by fun_prop
  have hs : t*(∫ w in (0 : ℝ)..1, (1+h*(t*w)/2)*Scalar.weight (t*w)) =
      ∫ z in (0 : ℝ)..t, (1+h*z/2)*Scalar.weight z := by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (fun z : ℝ => (1+h*z/2)*Scalar.weight z) t)
  have hsplit : (∫ w in (0 : ℝ)..1, (1+h*(t*w)/2)*Scalar.weight (t*w)) =
      Scalar.moment0 t+(h*t/2)*Scalar.moment1 t := by
    calc
      (∫ w in (0 : ℝ)..1, (1+h*(t*w)/2)*Scalar.weight (t*w)) =
          ∫ w in (0 : ℝ)..1, Scalar.weight (t*w)+(h*t/2)*(w*Scalar.weight (t*w)) := by
        apply intervalIntegral.integral_congr
        intro w _
        ring
      _ = Scalar.moment0 t+(h*t/2)*Scalar.moment1 t := by
        rw [intervalIntegral.integral_add (h0.intervalIntegrable 0 1)
          ((h1.intervalIntegrable 0 1).const_mul (h*t/2)), intervalIntegral.integral_const_mul]
        rfl
  exact hs.symm.trans (congrArg (fun I : ℝ => t*I) hsplit)

/-- Equation (6.5) is proved from (5.1), not used as an extra assumption. -/
theorem cubic_endpoint_identity (h t : ℝ) (ht : t ≠ 0) :
    t*endpoint 2 Scalar.weight h t = Scalar.integralCubic t (h*t) := by
  unfold endpoint
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [cubic_integral_substitution]
  unfold Scalar.integralCubic
  field_simp [ht]
  <;> ring

/-- The kernel-certified cubic supplies a genuinely admissible affine minorant
with one positive margin valid for every curvature and admissible endpoint. -/
theorem cubic_affine_isMinorant : ∃ Δ : ℝ, 0 < Δ ∧
    IsMinorant 2 Scalar.weight
      (fun h => Scalar.slope*h+(-Scalar.slope*Scalar.target+Δ/2)) := by
  obtain ⟨Δ, hΔ, hcertificate⟩ := Scalar.integral_cubic_certificate
  refine ⟨Δ, hΔ, ?_⟩
  apply minorant_of_lower (by norm_num : 2 ≤ (2 : ℕ)) cubicWeight_isWeight (by fun_prop)
    (affine_growth Scalar.slope (-Scalar.slope*Scalar.target+Δ/2)) 1 (by norm_num)
    (fun z _ => cubicWeight_le_one z)
  intro h t ht
  have hp : (-2 : ℝ) ≤ h*t := by simpa using ht.2.2
  have hcert := hcertificate t (h*t) ⟨ht.1.le, ht.2.1⟩ hp
  rw [← cubic_endpoint_identity h t (ne_of_gt ht.1)] at hcert
  have hmargin := mul_le_mul_of_nonneg_right ht.2.1 hΔ.le
  by_contra hn
  have hgap : 0 < Scalar.slope*h+(-Scalar.slope*Scalar.target+Δ/2)-
      endpoint 2 Scalar.weight h t := by linarith
  have hstrict := mul_pos ht.1 hgap
  nlinarith

/-- The strict upper bound is uniform before taking the supremum. -/
theorem dimension_three_upper : value 2 < (4 : ℝ)/49 := by
  obtain ⟨Δ, hΔ, hminorant⟩ := cubic_affine_isMinorant
  let D : ℝ := 2*Scalar.slope*(1-Scalar.target)+Δ
  have hc : 0 < Scalar.slope := by norm_num [Scalar.slope]
  have hT : Scalar.target < 1 := by norm_num [Scalar.target]
  have hD : 0 < D := by dsimp [D]; positivity
  have hall : ∀ u ∈ feasibleParameters 2,
      u ≤ (2*Scalar.slope*Scalar.target-Δ)/D := by
    intro u hu
    obtain ⟨hu0, ν, hν, hfirst, hmean, hconstraints⟩ := hu
    letI : IsProbabilityMeasure ν := hν
    have hB := hconstraints Scalar.weight _ hminorant
    rw [integral_affine hfirst] at hB
    have hratio : Scalar.slope*(u/(1+u)) ≤ Scalar.slope*Scalar.target-Δ/2 := by
      nlinarith [mul_le_mul_of_nonneg_left hmean hc.le]
    have hratio' : Scalar.slope*u/(1+u) ≤ Scalar.slope*Scalar.target-Δ/2 := by
      simpa only [mul_div_assoc] using hratio
    have hmul := (div_le_iff₀ (by positivity : 0 < 1+u)).mp hratio'
    apply (le_div_iff₀ hD).mpr
    dsimp [D]
    nlinarith
  have hsup : value 2 ≤ (2*Scalar.slope*Scalar.target-Δ)/D :=
    csSup_le (feasible_nonempty (by norm_num : 2 ≤ (2 : ℕ))) hall
  apply hsup.trans_lt
  apply (div_lt_iff₀ hD).mpr
  dsimp [D]
  norm_num [Scalar.slope, Scalar.target] at *
  nlinarith

/-- The full displayed dimension-three conclusion of Theorem 6.3. -/
theorem dimension_three_interval : (1 : ℝ)/13 ≤ value 2 ∧ value 2 < 4/49 :=
  ⟨dimension_three_lower, dimension_three_upper⟩


end HarmonicMeasure.Relaxation

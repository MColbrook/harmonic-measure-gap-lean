module

public import Mathlib.Tactic
public import HarmonicMeasure.RadiusBudget

@[expose] public section


/-! Elementary lower-increment rules used for the literal expanding-ball
functional. Every constant is explicit; no absolute continuity is assumed. -/
noncomputable section
open Set MeasureTheory
namespace HarmonicMeasure.Contact

/-- Multiplication by a bounded positive Lipschitz factor preserves a lower
increment bound for a bounded nonnegative function. -/
theorem lower_increment_mul (a₁ a₂ f₁ f₂ A B C L δ : ℝ)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₂A : a₂ ≤ A)
    (hf₁ : 0 ≤ f₁) (hf₁B : f₁ ≤ B)
    (hinc : -C*δ ≤ f₂-f₁) (hLip : |a₂-a₁| ≤ L*δ) :
    -(A*C+L*B)*δ ≤ a₂*f₂-a₁*f₁ := by
  have hfirst := mul_le_mul_of_nonneg_left hinc ha₂
  have hAC := mul_le_mul_of_nonneg_right ha₂A (mul_nonneg hC hδ)
  have hdiff : a₁-a₂ ≤ L*δ := by linarith [neg_le_abs (a₂-a₁)]
  have hsecond := mul_le_mul_of_nonneg_right hdiff hf₁
  have hLB := mul_le_mul_of_nonneg_left hf₁B (mul_nonneg hL hδ)
  nlinarith

/-- A nondecreasing Lipschitz map preserves a lower increment bound, even
where the inner function has jumps or has no classical derivative. -/
theorem lower_increment_monotone_lipschitz (Γ : ℝ → ℝ) (K C δ x₁ x₂ : ℝ)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hMono : MonotoneOn Γ (Ici (0 : ℝ)))
    (hLip : |Γ x₂-Γ x₁| ≤ K*|x₂-x₁|)
    (hinc : -C*δ ≤ x₂-x₁) :
    -(K*C)*δ ≤ Γ x₂-Γ x₁ := by
  by_cases horder : x₁ ≤ x₂
  · have hm := hMono hx₁ hx₂ horder
    have hn : 0 ≤ K*C*δ := by positivity
    linarith
  · have hlt : x₂ < x₁ := lt_of_not_ge horder
    have hd : |x₂-x₁| = x₁-x₂ := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    have hg : Γ x₁-Γ x₂ ≤ |Γ x₂-Γ x₁| := by
      simpa only [neg_sub] using neg_le_abs (Γ x₂-Γ x₁)
    have hp := mul_le_mul_of_nonneg_left (show x₁-x₂ ≤ C*δ by linarith) hK
    rw [hd] at hLip
    nlinarith

/-- The three actual operations in F=(Q/r²) Γ((r/Q)Q⁺_r) yield a
monotone-linear budget once their elementary bounded Lipschitz estimates
have been established. This lemma retains all jump and Cantor variation. -/
theorem radius_budget_of_three_factors (q a b f Γ : ℝ → ℝ)
    (r₀ r₁ A B C L K U V N : ℝ) (hr : r₀ ≤ r₁)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V) (hN : 0 ≤ N)
    (ha : ∀ r ∈ Icc r₀ r₁, 0 ≤ a r ∧ a r ≤ A)
    (hf : ∀ r ∈ Icc r₀ r₁, 0 ≤ f r ∧ f r ≤ B)
    (hfl : ∀ s ∈ Icc r₀ r₁, ∀ t ∈ Icc r₀ r₁, s ≤ t → -C*(t-s) ≤ f t-f s)
    (hal : ∀ s ∈ Icc r₀ r₁, ∀ t ∈ Icc r₀ r₁, s ≤ t → |a t-a s| ≤ L*(t-s))
    (hMono : MonotoneOn Γ (Ici (0 : ℝ)))
    (hΓ : ∀ z ∈ Ici (0 : ℝ), 0 ≤ Γ z ∧ Γ z ≤ U)
    (hΓl : ∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), |Γ x-Γ y| ≤ K*|x-y|)
    (hb : ∀ r ∈ Icc r₀ r₁, 0 ≤ b r ∧ b r ≤ V)
    (hbl : ∀ s ∈ Icc r₀ r₁, ∀ t ∈ Icc r₀ r₁, s ≤ t → |b t-b s| ≤ N*(t-s))
    (hq : ∀ r ∈ Icc r₀ r₁, q r = b r*Γ (a r*f r)) :
    IntervalIntegrable (deriv q) volume r₀ r₁ ∧
      (∫ r in r₀..r₁, deriv q r) ≤ q r₁-q r₀ := by
  apply radius_budget_of_lower_increment q r₀ r₁ (V*(K*(A*C+L*B))+N*U) hr
  intro s hs t ht hst
  have hδ : 0 ≤ t-s := sub_nonneg.mpr hst
  have hsaf : 0 ≤ a s*f s := mul_nonneg (ha s hs).1 (hf s hs).1
  have htaf : 0 ≤ a t*f t := mul_nonneg (ha t ht).1 (hf t ht).1
  have hinner := lower_increment_mul (a s) (a t) (f s) (f t) A B C L (t-s)
    hδ hA hB hC hL (ha s hs).1 (ha t ht).1 (ha t ht).2
    (hf s hs).1 (hf s hs).2 (hfl s hs t ht hst) (hal s hs t ht hst)
  have hcomp := lower_increment_monotone_lipschitz Γ K (A*C+L*B) (t-s) (a s*f s) (a t*f t)
    hK (by positivity) hδ hsaf htaf hMono
    (hΓl _ htaf _ hsaf) hinner
  rw [hq s hs, hq t ht]
  exact lower_increment_mul (b s) (b t) (Γ (a s*f s)) (Γ (a t*f t)) V U (K*(A*C+L*B)) N (t-s)
    hδ hV hU (by positivity) hN (hb s hs).1 (hb t ht).1 (hb t ht).2
    (hΓ _ hsaf).1 (hΓ _ hsaf).2 hcomp (hbl s hs t ht hst)

end HarmonicMeasure.Contact

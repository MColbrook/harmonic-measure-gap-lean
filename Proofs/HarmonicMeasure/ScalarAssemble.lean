module

public import HarmonicMeasure.ScalarLarge

@[expose] public section


/-! Assembly of the two analytic branches and the finite negative-p strip.
The negative-strip proof is an explicit argument, supplied by the completed
certificate backend when constructing the final closed theorem. -/

noncomputable section
namespace HarmonicMeasure.Scalar

theorem cubic_certificate_from_strip
    (hnegative : ∀ g p : ℝ, g ∈ Set.Icc (99 / 1000 : ℝ) 1 →
      p ∈ Set.Icc (-2 : ℝ) 0 →
      (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) p) :
    ∃ Δ : ℝ, 0 < Δ ∧
      ∀ t p : ℝ, t ∈ Set.Icc (0 : ℝ) 2 → -2 ≤ p →
        slope * (p - target * t) + Δ ≤ cubic t p := by
  refine ⟨1 / 20000, by norm_num, ?_⟩
  intro t p ht hp
  by_cases hsmall : t ≤ tau
  · have hs := cubic_small_margin t p hsmall hp
    linarith
  · have htau : (0 : ℝ) < tau := by unfold tau; norm_num
    have ht0 : 0 < t := lt_trans htau (lt_of_not_ge hsmall)
    let g : ℝ := tau / t
    have hweight : weight t = g := by
      simp only [weight, ite_eq_right hsmall]
      rfl
    have hgt : g * t = tau := by
      dsimp [g]
      field_simp [ne_of_gt ht0]
    have hglo : (99 / 1000 : ℝ) ≤ g := by
      dsimp [g]
      apply (le_div_iff₀ ht0).mpr
      unfold tau
      linarith [ht.2]
    have hghi : g ≤ 1 := by
      dsimp [g]
      exact (div_le_one ht0).mpr (le_of_lt (lt_of_not_ge hsmall))
    have hg0 : 0 < g := by linarith
    have hi := cubic_large_formula t p g hweight hgt (ne_of_gt hg0)
    by_cases hp0 : 0 ≤ p
    · have hm := large_nonnegative_margin g p hglo hp0
      linarith
    · have hm := hnegative g p ⟨hglo, hghi⟩ ⟨hp, le_of_not_ge hp0⟩
      linarith


end HarmonicMeasure.Scalar

module

public import HarmonicMeasure.ScalarCore
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Complete coverage by a finite uniform grid

These elementary transport lemmas let a finite rational certificate imply an
inequality for every real point of the complete closed interval. The endpoint
at the right boundary is handled explicitly. Mathlib's natural-floor and
rational-cast theorems are reused; no computation supplies an axiom.
-/

noncomputable section
namespace HarmonicMeasure.Scalar

theorem uniform_grid_cover_nat (a b x : ℝ) (N : ℕ)
    (hN : 0 < N) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    ∃ k : ℕ, k < N ∧
      x ∈ Set.Icc (a + (b - a) * (k : ℝ) / (N : ℝ))
        (a + (b - a) * ((k : ℝ) + 1) / (N : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD : 0 < b - a := sub_pos.mpr hab
  by_cases hxb : x = b
  · subst x
    let k : ℕ := N - 1
    have hk : k < N := by dsimp [k]; omega
    have hka : k + 1 = N := by dsimp [k]; omega
    have hkAr : (k : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hka
    have hkR : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt hk)
    have hl : (b - a) * (k : ℝ) / (N : ℝ) ≤ b - a :=
      (div_le_iff₀ hNr).mpr (mul_le_mul_of_nonneg_left hkR hD.le)
    have hr : a + (b - a) * ((k : ℝ) + 1) / (N : ℝ) = b := by
      rw [hkAr]
      field_simp [ne_of_gt hNr]
      ring
    exact ⟨k, hk, by constructor <;> linarith⟩
  · have hxb' : x < b := lt_of_le_of_ne hx.2 hxb
    let θ : ℝ := (x - a) / (b - a) * (N : ℝ)
    have hθ0 : 0 ≤ θ :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1) hD.le) hNr.le
    have hfrac : (x - a) / (b - a) < (1 : ℝ) :=
      (div_lt_one hD).mpr (by linarith)
    have hθN : θ < (N : ℝ) := by
      dsimp [θ]
      nlinarith [mul_lt_mul_of_pos_right hfrac hNr]
    let k : ℕ := ⌊θ⌋₊
    have hfloor : (k : ℝ) ≤ θ := Nat.floor_le hθ0
    have hceil : θ < (k : ℝ) + 1 := Nat.lt_floor_add_one θ
    have hk : k < N := by exact_mod_cast (lt_of_le_of_lt hfloor hθN)
    have hθD : θ * (b - a) = (x - a) * (N : ℝ) := by
      dsimp [θ]
      field_simp [ne_of_gt hD]
    have hprodL := mul_le_mul_of_nonneg_right hfloor hD.le
    have hprodR := mul_lt_mul_of_pos_right hceil hD
    have hl : (b - a) * (k : ℝ) / (N : ℝ) ≤ x - a :=
      (div_le_iff₀ hNr).mpr (by nlinarith [hprodL, hθD])
    have hr : x - a ≤ (b - a) * ((k : ℝ) + 1) / (N : ℝ) :=
      (le_div_iff₀ hNr).mpr (by nlinarith [hprodR, hθD])
    exact ⟨k, hk, by constructor <;> linarith⟩

theorem uniform_grid_cover (a b x : ℝ) (N : ℕ)
    (hN : 0 < N) (hab : a < b) (hx : x ∈ Set.Icc a b) :
    ∃ k : Fin N,
      x ∈ Set.Icc (a + (b - a) * (k.val : ℝ) / (N : ℝ))
        (a + (b - a) * ((k.val : ℝ) + 1) / (N : ℝ)) := by
  rcases uniform_grid_cover_nat a b x N hN hab hx with ⟨k, hk, hcell⟩
  exact ⟨⟨k, hk⟩, hcell⟩

theorem uniform_grid_bound (f : ℝ → ℝ) (a b δ : ℝ) (N : ℕ)
    (hN : 0 < N) (hab : a < b)
    (hcell : ∀ k : Fin N, ∀ x ∈
      Set.Icc (a + (b - a) * (k.val : ℝ) / (N : ℝ))
        (a + (b - a) * ((k.val : ℝ) + 1) / (N : ℝ)), δ ≤ f x) :
    ∀ x ∈ Set.Icc a b, δ ≤ f x := by
  intro x hx
  rcases uniform_grid_cover a b x N hN hab hx with ⟨k, hk⟩
  exact hcell k x hk

/-- Rational Bernstein coefficient checks imply the full real interval bound. -/
theorem rational_bernstein_lower (a b c d u v δ : ℚ) (x : ℝ)
    (huv : u < v) (hx : x ∈ Set.Icc (u : ℝ) (v : ℝ))
    (h0 : δ ≤ a + u * (b + u * (c + u * d)))
    (h1 : δ ≤ a + u * (b + u * (c + u * d)) +
      (v - u) * (b + u * (2 * c + 3 * u * d)) / 3)
    (h2 : δ ≤ a + v * (b + v * (c + v * d)) -
      (v - u) * (b + v * (2 * c + 3 * v * d)) / 3)
    (h3 : δ ≤ a + v * (b + v * (c + v * d))) :
    (δ : ℝ) ≤ poly (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ) x := by
  refine poly_bernstein_lower (a : ℝ) (b : ℝ) (c : ℝ) (d : ℝ)
    (u : ℝ) (v : ℝ) (δ : ℝ) x (by exact_mod_cast huv) hx ?_ ?_ ?_ ?_
  · simp only [poly]
    exact_mod_cast h0
  · simp only [poly, deriv]
    exact_mod_cast h1
  · simp only [poly, deriv]
    exact_mod_cast h2
  · simp only [poly]
    exact_mod_cast h3


end HarmonicMeasure.Scalar

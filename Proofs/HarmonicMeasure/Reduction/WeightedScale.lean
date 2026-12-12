module

public import HarmonicMeasure.Reduction.WeightedLaw

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace HarmonicMeasure.Reduction

variable {X : Type*} [MeasurableSpace X]

theorem scaled_integral_weightedLaw (μ : Measure X) (w h : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hm : Measurable w) (hZ : 0 < totalWeight μ w)
    (hh : Measurable h) (B : ℝ → ℝ) (hB : Measurable B) :
    totalWeight μ w * (∫ y, B y ∂weightedLaw μ w h) =
      ∫ x, w x * B (h x) ∂μ := by
  rw [integral_weightedLaw μ w h hw hm hZ hh B hB]
  field_simp [hZ.ne']

theorem bounded_trace_over_diverging_scale (ℓ F : ℕ → ℝ)
    (hℓ : ∀ n, 0 < ℓ n) (hℓlim : Tendsto ℓ atTop atTop)
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    Tendsto (fun n => F n / ℓ n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n => (ℓ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hℓlim
  apply squeeze_zero (fun n => div_nonneg (hF n).1 (hℓ n).le) _ hinv
  intro n
  have h := div_le_div_of_nonneg_right (hF n).2 (hℓ n).le
  simpa only [one_div] using h

theorem mean_lower_of_raw_comparison
    (Z ℓ A F M : ℕ → ℝ) (κ L : ℝ) (hκ : 0 < κ)
    (hℓ : ∀ n, 0 < ℓ n) (hℓlim : Tendsto ℓ atTop atTop)
    (hZlim : Tendsto (fun n => Z n / ℓ n) atTop (𝓝 κ))
    (hMlim : Tendsto M atTop (𝓝 L))
    (hF : ∀ n, 0 ≤ F n ∧ F n ≤ 1)
    (hcomparison : ∀ n, A n - F n ≤ Z n * M n)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, κ - 1 - ε ≤ A n / ℓ n) :
    (κ - 1) / κ ≤ L := by
  have hFlim := bounded_trace_over_diverging_scale ℓ F hℓ hℓlim hF
  have hDlim : Tendsto (fun n => Z n / ℓ n * M n + F n / ℓ n)
      atTop (𝓝 (κ * L)) := by simpa only [add_zero] using (hZlim.mul hMlim).add hFlim
  have hcomp (n : ℕ) : A n / ℓ n ≤ Z n / ℓ n * M n + F n / ℓ n := by
    calc
      A n / ℓ n ≤ (Z n * M n + F n) / ℓ n :=
        div_le_div_of_nonneg_right (by linarith [hcomparison n]) (hℓ n).le
      _ = _ := by ring
  have hprod : κ - 1 ≤ κ * L := by
    by_contra hn
    have hgap : κ * L < κ - 1 := lt_of_not_ge hn
    let ε : ℝ := (κ - 1 - κ * L) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hUpper : ∀ᶠ n in atTop,
        Z n / ℓ n * M n + F n / ℓ n < κ * L + ε :=
      (tendsto_order.mp hDlim).2 _ (by linarith)
    have hfalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hA ε hε, hUpper] with n hl hu
      have hc := hcomp n
      dsimp [ε] at hl hu
      linarith
    obtain ⟨n, hn⟩ := hfalse.exists
    exact hn
  apply (div_le_iff₀ hκ).mpr
  nlinarith

theorem minorant_upper_of_raw_numerator
    (Z ℓ N M : ℕ → ℝ) (κ L : ℝ) (hκ : 0 < κ)
    (hZlim : Tendsto (fun n => Z n / ℓ n) atTop (𝓝 κ))
    (hMlim : Tendsto M atTop (𝓝 L))
    (hidentity : ∀ n, N n = Z n * M n)
    (hN : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, N n / ℓ n ≤ ε) :
    L ≤ 0 := by
  have hlim : Tendsto (fun n => N n / ℓ n) atTop (𝓝 (κ * L)) := by
    have heq : (fun n => N n / ℓ n) = (fun n => Z n / ℓ n * M n) := by
      funext n
      rw [hidentity n]
      ring
    rw [heq]
    exact hZlim.mul hMlim
  have hprod : κ * L ≤ 0 := by
    by_contra hn
    have hp : 0 < κ * L := lt_of_not_ge hn
    have hlower : ∀ᶠ n in atTop, κ * L / 2 < N n / ℓ n :=
      (tendsto_order.mp hlim).1 _ (by linarith)
    have hfalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [hlower, hN (κ * L / 2) (by positivity)] with n hl hu
      linarith
    obtain ⟨n, hn⟩ := hfalse.exists
    exact hn
  nlinarith

end HarmonicMeasure.Reduction


module

public import HarmonicMeasure.SpatialMinorantBudget

@[expose] public section


/-! Passing the actual good/bad spatial error budget through the diverging
logarithmic scale. The conclusion is the eventual upper estimate used by
the existing curvature-law transport theorem; no limit-law inequality is
an input. The good-region and trimming choices precede the large-n limit. -/

noncomputable section
open Filter
open scoped Topology

namespace HarmonicMeasure.Contact

theorem minorant_numerator_upper_of_spatial_budgets
    {ι : Type*} (N Z ℓ : ℕ → ℝ) (bad : ι → ℕ → ℝ) (κ C : ℝ)
    (hC : 0≤C) (hℓ : ∀ n, 0<ℓ n) (hℓlim : Tendsto ℓ atTop atTop)
    (hZ : Tendsto (fun n => Z n/ℓ n) atTop (𝓝 κ))
    (htrim : ∀ η : ℝ, 0<η → ∃ i : ι, ∀ᶠ n in atTop, bad i n/ℓ n≤η)
    (hbudget : ∀ i : ι, ∀ γ : ℝ, 0<γ → ∃ A : ℝ, ∀ᶠ n in atTop,
      N n≤A+γ*Z n+C*bad i n) :
    ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop, N n/ℓ n≤δ := by
  intro δ hδ
  let Z₀ : ℝ := |κ|+1
  have hZ₀ : 0≤Z₀ := by dsimp [Z₀]; positivity
  have hZbound : ∀ᶠ n in atTop, Z n/ℓ n≤Z₀ := by
    have hb := (tendsto_order.mp hZ).2 (κ+1) (by linarith)
    filter_upwards [hb] with n hn
    exact hn.le.trans (by dsimp [Z₀]; linarith [le_abs_self κ])
  let γ : ℝ := δ/(3*(Z₀+1))
  let η : ℝ := δ/(3*(C+1))
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hη : 0<η := by dsimp [η]; positivity
  have hγid : γ*(3*(Z₀+1))=δ := by dsimp [γ]; field_simp
  have hηid : η*(3*(C+1))=δ := by dsimp [η]; field_simp
  have hγZ : γ*Z₀≤δ/3 := by nlinarith
  have hCη : C*η≤δ/3 := by nlinarith
  obtain ⟨i,hi⟩ := htrim η hη
  obtain ⟨A,hA⟩ := hbudget i γ hγ
  have hAlim : Tendsto (fun n => A/ℓ n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hℓlim)
  have hAbound : ∀ᶠ n in atTop, A/ℓ n≤δ/3 := by
    have hb := (tendsto_order.mp hAlim).2 (δ/3) (by positivity)
    exact hb.mono (fun _ hn => hn.le)
  filter_upwards [hA,hi,hZbound,hAbound] with n hn hbad hzn han
  have hdiv : N n/ℓ n≤A/ℓ n+γ*(Z n/ℓ n)+C*(bad i n/ℓ n) := by
    calc
      _ ≤ (A+γ*Z n+C*bad i n)/ℓ n :=
        div_le_div_of_nonneg_right hn (hℓ n).le
      _ = _ := by ring
  have hb := mul_le_mul_of_nonneg_left hbad hC
  have hz := mul_le_mul_of_nonneg_left hzn hγ.le
  linarith


end HarmonicMeasure.Contact

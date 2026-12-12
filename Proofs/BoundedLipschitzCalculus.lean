module

public import Mathlib.Tactic

@[expose] public section


/-! Elementary bounded Lipschitz operations with explicit constants. -/
noncomputable section
open Set
namespace HarmonicMeasure.Contact

theorem nonnegative_lipschitz_product (I : Set ℝ) (f g : ℝ → ℝ) (Bf Bg Lf Lg : ℝ)
    (hBf : 0≤Bf) (hBg : 0≤Bg) (hLf : 0≤Lf) (hLg : 0≤Lg)
    (hf : ∀ r ∈ I, 0≤f r ∧ f r≤Bf) (hg : ∀ r ∈ I, 0≤g r ∧ g r≤Bg)
    (hfl : ∀ s ∈ I, ∀ t ∈ I, |f s-f t|≤Lf*|s-t|)
    (hgl : ∀ s ∈ I, ∀ t ∈ I, |g s-g t|≤Lg*|s-t|) :
    (∀ r ∈ I, 0≤f r*g r ∧ f r*g r≤Bf*Bg) ∧
      ∀ s ∈ I, ∀ t ∈ I, |f s*g s-f t*g t|≤(Bf*Lg+Bg*Lf)*|s-t| := by
  constructor
  · intro r hr
    exact ⟨mul_nonneg (hf r hr).1 (hg r hr).1,
      mul_le_mul (hf r hr).2 (hg r hr).2 (hg r hr).1 hBf⟩
  · intro s hs t ht
    have heq : f s*g s-f t*g t=f s*(g s-g t)+g t*(f s-f t) := by ring
    rw [heq]
    calc
      _ ≤ |f s*(g s-g t)|+|g t*(f s-f t)| := abs_add_le _ _
      _ = f s*|g s-g t|+g t*|f s-f t| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (hf s hs).1,abs_of_nonneg (hg t ht).1]
      _ ≤ Bf*(Lg*|s-t|)+Bg*(Lf*|s-t|) :=
        add_le_add (mul_le_mul (hf s hs).2 (hgl s hs t ht) (abs_nonneg _) hBf)
          (mul_le_mul (hg t ht).2 (hfl s hs t ht) (abs_nonneg _) hBg)
      _ = _ := by ring

theorem nonnegative_lipschitz_inv (I : Set ℝ) (f : ℝ → ℝ) (m L : ℝ)
    (hm : 0<m) (hL : 0≤L) (hf : ∀ r ∈ I, m≤f r)
    (hfl : ∀ s ∈ I, ∀ t ∈ I, |f s-f t|≤L*|s-t|) :
    (∀ r ∈ I, 0≤(f r)⁻¹ ∧ (f r)⁻¹≤m⁻¹) ∧
      ∀ s ∈ I, ∀ t ∈ I, |(f s)⁻¹-(f t)⁻¹|≤(L/m^2)*|s-t| := by
  have hp (r : ℝ) (hr : r∈I) : 0<f r := hm.trans_le (hf r hr)
  constructor
  · intro r hr
    exact ⟨inv_nonneg.mpr (hp r hr).le,inv_anti₀ hm (hf r hr)⟩
  · intro s hs t ht
    have hprod : m^2≤f s*f t := by
      simpa only [pow_two] using mul_le_mul (hf s hs) (hf t ht) hm.le (hp s hs).le
    have heq : (f s)⁻¹-(f t)⁻¹=(f t-f s)/(f s*f t) := by
      field_simp [(hp s hs).ne',(hp t ht).ne']
      <;>ring
    rw [heq,abs_div,abs_of_pos (mul_pos (hp s hs) (hp t ht)),abs_sub_comm]
    calc
      _ ≤ |f s-f t|/m^2 :=
        div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hm) hprod
      _ ≤ (L*|s-t|)/m^2 := div_le_div_of_nonneg_right (hfl s hs t ht) (sq_nonneg m)
      _ = _ := by ring

end HarmonicMeasure.Contact

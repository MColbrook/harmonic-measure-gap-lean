module

public import HarmonicMeasure.TailMinima

@[expose] public section


/-! Uniform block gain of the actual tail infimum. A common linear lower
bound and one actual upper value choose a block threshold independently of
the entire coercive sequence, as required for a high-probability statement. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

 theorem tailMinimum_linear_lower (b : ℕ → ℝ) (hb : Tendsto b atTop atTop)
    (a B : ℝ) (ha : 0≤a) (hlower : ∀ k : ℕ,a*(k : ℝ)-B≤b k) (j : ℕ) :
    a*(j : ℝ)-B≤tailMinimum b j := by
  obtain ⟨k,hjk,heq⟩ := tailMinimum_attained b hb j
  rw [heq]
  have hjkr : (j : ℝ)≤k := by exact_mod_cast hjk
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hjkr ha) B).trans (hlower k)

 theorem eventually_uniform_tailMinimum_gain (a D B : ℝ) (ha : 0<a)
    (C0 : ℕ) (hC : a*(C0 : ℝ)>D+1) :
    ∀ᶠ n : ℕ in atTop,∀ b : ℕ → ℝ,Tendsto b atTop atTop →
      (∀ k : ℕ,a*(k : ℝ)-B≤b k) → b n≤D*(n : ℝ) →
        (n : ℝ)<tailMinimum b (C0*n)-tailMinimum b n := by
  let δ : ℝ := a*(C0 : ℝ)-D-1
  have hδ : 0<δ := by dsimp [δ];linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (B/δ)
  have hN' : B<(N : ℝ)*δ := (div_lt_iff₀ hδ).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn b hb hlower hupper
  have hnr : (N : ℝ)≤n := by exact_mod_cast hn
  have hnB : B<(n : ℝ)*δ := hN'.trans_le (mul_le_mul_of_nonneg_right hnr hδ.le)
  have hL := tailMinimum_linear_lower b hb a B ha.le hlower (C0*n)
  have hU := (tailMinimum_le b hb le_rfl).trans hupper
  push_cast at hL
  dsimp [δ] at hnB
  nlinarith only [hL,hU,hnB]

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.SurvivalExponential

@[expose] public section


/-! Explicit endpoint-loss control and its genuine zero limit. This scalar
lemma is applied to the already derived Brownian capacity-crossing bound. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.Approximation

theorem endpoint_loss_exponential_le (c D R w : ℝ)
    (hc : 0 ≤ c) (hD : 0 ≤ D) (hR : 1 ≤ R) :
    Real.exp (-(c/R)*((w-12*D)/2)) ≤
      Real.exp (6*c*D)*Real.exp (-(c/2)*(w/R)) := by
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hA : 0 ≤ 6*c*D := by positivity
  have hsmall : (6*c*D)/R ≤ 6*c*D :=
    (div_le_iff₀ hRp).mpr (le_mul_of_one_le_right hA hR)
  have heq : -(c/R)*((w-12*D)/2)=(6*c*D)/R-(c/2)*(w/R) := by
    field_simp
    <;> ring
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [heq]
  linarith only [hsmall]

theorem tendsto_endpoint_loss_exponential_zero (c D : ℝ)
    (hc : 0 < c) (hD : 0 ≤ D) (R w : ℕ → ℝ)
    (hR : ∀ᶠ n in atTop,1 ≤ R n)
    (hRatio : Tendsto (fun n => w n/R n) atTop atTop) :
    Tendsto (fun n => Real.exp (-(c/R n)*((w n-12*D)/2))) atTop (𝓝 0) := by
  have hNeg : -(c/2) < 0 := by linarith only [hc]
  have hUpper : Tendsto (fun n => Real.exp (6*c*D)*
      Real.exp (-(c/2)*(w n/R n))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (hRatio.const_mul_atTop_of_neg hNeg)).const_mul
        (Real.exp (6*c*D))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun n => (Real.exp_pos _).le))
    (hR.mono (fun n hn => endpoint_loss_exponential_le c D (R n) (w n) hc.le hD hn))

theorem tendsto_nonnegative_of_crossing_bound (p : ℕ → ℝ)
    (hp : ∀ n,0 ≤ p n) (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (R w : ℕ → ℝ) (hR : ∀ᶠ n in atTop,1 ≤ R n)
    (hRatio : Tendsto (fun n => w n/R n) atTop atTop)
    (hBound : ∀ᶠ n in atTop,p n ≤ Real.exp (-(c/R n)*((w n-12*D)/2))) :
    Tendsto p atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_endpoint_loss_exponential_zero c D hc hD R w hR hRatio)
    (Eventually.of_forall hp) hBound

end HarmonicMeasure.Approximation

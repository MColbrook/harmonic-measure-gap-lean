module

public import SmallTimeGaussianTail

@[expose] public section


/-! The exact scalar coefficient in the off-diagonal derivative envelope
vanishes at heat time zero. This uses Mathlib's proved exponential-versus-
real-power limit; it does not evaluate the exponential natively. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000

theorem smallTimeTailCoefficient_tendsto_zero (d : ℕ) (r : ℝ) (hr : 0<r) :
    Tendsto (smallTimeTailCoefficient d r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : 0<r^2/8 := by positivity
  have hPow : Tendsto (fun u : ℝ => u^(d+3)*Real.exp (-(r^2/8)*u)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d+3 : ℕ) : ℝ) (r^2/8) hc
  have hInv : Tendsto (fun t : ℝ => 1/t) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [one_div] using (tendsto_inv_nhdsGT_zero : Tendsto (fun t : ℝ => t⁻¹) (𝓝[>] (0 : ℝ)) atTop)
  have hLim : Tendsto (fun t : ℝ =>
      (48*(4*Real.pi)^(-(d : ℝ)/2))*((1/t)^(d+3)*Real.exp (-(r^2/8)*(1/t))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (hPow.comp hInv).const_mul
      (48*(4*Real.pi)^(-(d : ℝ)/2))
  have heq : smallTimeTailCoefficient d r=(fun t : ℝ =>
      (48*(4*Real.pi)^(-(d : ℝ)/2))*((1/t)^(d+3)*Real.exp (-(r^2/8)*(1/t)))) := by
    funext t
    dsimp only [smallTimeTailCoefficient]
    have he : -r^2/(8*t)=-(r^2/8)*(1/t) := by ring
    rw [he]
    ring
  rwa [heq]

end HarmonicMeasure.Annular

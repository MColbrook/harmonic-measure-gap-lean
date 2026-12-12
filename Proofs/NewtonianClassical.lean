module

public import NewtonianBasic
public import FundamentalProfiles
public import RadialDivergenceCore

@[expose] public section


/-!
# The actual scalar Newtonian profile away from its pole

The coefficient is the explicit `1 / ((d - 2) * d * volume (ball 0 1))`
already used by `newtonianKernel`. This file proves its scalar gradient and
the vanishing of the trace of the derivative of that gradient off the origin.
It does not assert the distributional identity at the pole.

Reuse: Murat Akman's MIT-licensed `FundamentalProfiles.lean` and
`RadialDivergenceCore.lean`, from `makmanx.github.io` commit
`e2a5ea98194ce82d5828af6a5d0651c001d30e9b`, supply genuine derivatives
of arbitrary real norm powers and the radial divergence formula. The
corresponding license is retained in the private port. No subcritical
specialization of a theorem requiring `p >= d` is used.
-/

noncomputable section

open Filter InnerProductSpace
open scoped Topology

namespace HarmonicMeasure.Potential

def newtonianFundamental (d : ℕ) (x : Euclidean d) : ℝ :=
  (newtonianCoefficient d).toReal * ‖x‖ ^ (2 - (d : ℝ))

theorem newtonianFundamental_nonneg (d : ℕ) (x : Euclidean d) :
    0 ≤ newtonianFundamental d x :=
  mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (norm_nonneg _) _)

/-- The real scalar profile equals the actual extended-valued kernel off
its pole. Its value at the pole is not used to erase the infinite kernel. -/
theorem newtonianFundamental_eq_kernel_toReal (d : ℕ) (hd : 3 ≤ d)
    {x : Euclidean d} (_hx : x ≠ 0) :
    newtonianFundamental d x = (newtonianKernel d x 0).toReal := by
  have hexp : (2 - (d : ℝ)) = -((d - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    norm_num
  rw [newtonianKernel_eq]
  simp only [sub_zero, ENNReal.toReal_div, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (norm_nonneg _)]
  simp only [newtonianFundamental, hexp, Real.rpow_neg (norm_nonneg _),
    Real.rpow_natCast, div_eq_mul_inv]

theorem hasGradientAt_newtonianFundamental (d : ℕ) {x : Euclidean d}
    (hx : x ≠ 0) :
    HasGradientAt (newtonianFundamental d)
      (((newtonianCoefficient d).toReal * (2 - (d : ℝ)) *
        ‖x‖ ^ (-(d : ℝ))) • x) x := by
  change HasGradientAt
    (BMCompactPDE.radialPowerProfile (newtonianCoefficient d).toReal (2 - (d : ℝ))) _ _
  have h := BMCompactPDE.hasGradientAt_scalar_norm_rpow
    (newtonianCoefficient d).toReal (2 - (d : ℝ)) hx
  simpa only [show (2 - (d : ℝ)) - 2 = -(d : ℝ) by ring] using h

theorem gradient_newtonianFundamental (d : ℕ) {x : Euclidean d}
    (hx : x ≠ 0) :
    gradient (newtonianFundamental d) x =
      ((newtonianCoefficient d).toReal * (2 - (d : ℝ)) *
        ‖x‖ ^ (-(d : ℝ))) • x :=
  (hasGradientAt_newtonianFundamental d hx).gradient

/-- The actual Newtonian scalar profile is classically harmonic off the pole,
where the operator is explicitly the trace of the derivative of its gradient. -/
theorem classicalDivergence_gradient_newtonianFundamental (d : ℕ)
    {x : Euclidean d} (hx : x ≠ 0) :
    BMCompactPDE.classicalDivergence (gradient (newtonianFundamental d)) x = 0 := by
  let a : ℝ := (newtonianCoefficient d).toReal * (2 - (d : ℝ))
  let V : Euclidean d → Euclidean d := fun y => ‖y‖ ^ (-(d : ℝ)) • y
  have heq : gradient (newtonianFundamental d) =ᶠ[𝓝 x] fun y => a • V y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    rw [gradient_newtonianFundamental d hy]
    simp only [a, V, smul_smul]
  have hdiv : BMCompactPDE.classicalDivergence
      (gradient (newtonianFundamental d)) x =
      BMCompactPDE.classicalDivergence (fun y => a • V y) x := by
    unfold BMCompactPDE.classicalDivergence
    rw [heq.fderiv_eq]
  rw [hdiv, BMCompactPDE.classicalDivergence_const_smul a
    (BMCompactPDE.hasFDerivAt_norm_rpow_smul (-(d : ℝ)) hx).differentiableAt]
  rw [BMCompactPDE.classicalDivergence_norm_rpow_smul (-(d : ℝ)) hx]
  simp [Euclidean]

end HarmonicMeasure.Potential


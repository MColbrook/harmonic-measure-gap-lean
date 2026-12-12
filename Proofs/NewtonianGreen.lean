module

public import PDEFoundation.Analysis.Newtonian.Representation.Identities

@[expose] public section


/-!
# Actual Newtonian Green identities in native Euclidean coordinates

The imported Apache-2.0 source is the selective EllipticRegularityLean port
at commit `1e29da02bcc6e3c2359a5b8e0559e76d02ec4002`, authored by Scott
Armstrong, Tuomo Kuusi and Amélie Loher. Its exact source, license and small
Lean 4.35 compatibility changes are retained beside the private port.

The singular vector field is explicitly
`E(z) = z / (d * volume(unitBall) * |z|^d)`. The following first-derivative
test identity is an actual integral theorem. The regularized scalar
integration-by-parts identity also uses the actual derivatives of the smooth
radial primitive. The distributional second-derivative identity for the
singular scalar profile will require a separate limit proof.
-/

noncomputable section

open MeasureTheory Filter Set PDE PDE.NewtonRepresentation
open scoped Topology

namespace HarmonicMeasure.Potential.Native

variable {d : ℕ}

theorem newtonKernel_neg (z : Vec d) : newtonKernel (-z) = -newtonKernel z := by
  simp only [newtonKernel, vecEuclideanNorm_neg, smul_neg]

theorem vecDot_neg_left (a b : Vec d) : vecDot (-a) b = -vecDot a b := by
  simp only [vecDot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- The actual weak point-source identity for the normalized vector field.
It states the test integral explicitly rather than assuming a divergence
equation for the field. -/
theorem integral_newtonKernel_gradient (hd : 0 < d) {g : Vec d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgc : HasCompactSupport g) (x : Vec d) :
    ∫ y, vecDot (newtonKernel (y - x)) (classicalGradient g y) = -g x := by
  have h := green_representation hd hg hgc x
  have heq : (fun y => vecDot (newtonKernel (x - y)) (classicalGradient g y)) =
      fun y => -vecDot (newtonKernel (y - x)) (classicalGradient g y) := by
    funext y
    rw [show x - y = -(y - x) by abel, newtonKernel_neg, vecDot_neg_left]
  rw [heq, integral_neg] at h
  linarith

/-- A genuine integration-by-parts identity for the smooth scalar radial
primitive, before passing to the singular limit. -/
theorem integral_regPotential_mul_laplacian {ε : ℝ} (hε : ε ≠ 0)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∫ y, regPotential d ε y * euclideanCoordLaplacian g y =
      -∫ y, vecDot (regKernel ε y) (classicalGradient g y) := by
  have ha := contDiff_one_regPotential (d := d) hε
  have hIntLeft (i : Fin d) : Integrable
      (fun y => regPotential d ε y * euclideanCoordSecondDeriv i i g y) :=
    integrable_mul_fderiv ha.continuous
      ((contDiff_euclideanCoordDeriv hg i).of_le (by simp))
      (hasCompactSupport_euclideanCoordDeriv hgc i) (basisVec i)
  have hIntRight (i : Fin d) : Integrable
      (fun y => regKernel ε y i * classicalGradient g y i) := by
    exact ((contDiff_regKernel_apply hε i).continuous.mul
      (contDiff_euclideanCoordDeriv hg i).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_euclideanCoordDeriv hgc i).mul_left
  have heq (i : Fin d) :
      (∫ y, regPotential d ε y * euclideanCoordSecondDeriv i i g y) =
        -∫ y, regKernel ε y i * classicalGradient g y i := by
    have h := integral_mul_fderiv_eq ha
      ((contDiff_euclideanCoordDeriv hg i).of_le (by simp))
      (hasCompactSupport_euclideanCoordDeriv hgc i) (basisVec i)
    simpa only [euclideanCoordSecondDeriv, fderiv_regPotential_apply hε,
      vecDot_basisVec_right, euclideanCoordDeriv_eq_classicalGradient_apply] using h
  calc
    (∫ y, regPotential d ε y * euclideanCoordLaplacian g y) =
        ∑ i : Fin d, ∫ y, regPotential d ε y * euclideanCoordSecondDeriv i i g y := by
      simp only [euclideanCoordLaplacian, Finset.mul_sum]
      exact integral_finsetSum _ (fun i _ => hIntLeft i)
    _ = ∑ i : Fin d, -∫ y, regKernel ε y i * classicalGradient g y i :=
      Finset.sum_congr rfl (fun i _ => heq i)
    _ = -∫ y, vecDot (regKernel ε y) (classicalGradient g y) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      exact (integral_finsetSum _ (fun i _ => hIntRight i)).symm

end HarmonicMeasure.Potential.Native


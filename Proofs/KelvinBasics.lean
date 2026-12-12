module

public import NewtonianClassical
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section


/-! Literal unit inversion and the Newtonian Kelvin weight. Mathlib's
actual Euclidean inversion/involution/smoothness proofs are reused (Yury
Kudryashov, Apache-2.0); the explicit norm-power derivative is Murat Akman's
attributed MIT RadialFoundation proof. The Kelvin transform at zero uses
the real norm-power convention only; a removable extension will be separate.
-/

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

namespace HarmonicMeasure.Potential

def unitInversion (d : ℕ) (x : Euclidean d) : Euclidean d :=
  EuclideanGeometry.inversion (0 : Euclidean d) 1 x

def kelvinWeight (d : ℕ) (x : Euclidean d) : ℝ := ‖x‖ ^ (2-(d : ℝ))

def kelvinTransform (d : ℕ) (u : Euclidean d → ℝ) (x : Euclidean d) : ℝ :=
  kelvinWeight d x * u (unitInversion d x)

theorem unitInversion_eq_rpow (d : ℕ) (x : Euclidean d) :
    unitInversion d x = ‖x‖ ^ (-2 : ℝ) • x := by
  simp only [unitInversion, EuclideanGeometry.inversion, dist_zero_right, vsub_eq_sub,
    vadd_eq_add, sub_zero, add_zero, one_div, inv_pow]
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]

theorem norm_unitInversion (d : ℕ) (x : Euclidean d) : ‖unitInversion d x‖ = ‖x‖⁻¹ := by
  have h := EuclideanGeometry.dist_inversion_center (0 : Euclidean d) x (1 : ℝ)
  simpa only [unitInversion, dist_zero_right, one_pow, one_div] using h

theorem unitInversion_involutive (d : ℕ) : Function.Involutive (unitInversion d) :=
  EuclideanGeometry.inversion_involutive (0 : Euclidean d) (by norm_num : (1 : ℝ) ≠ 0)

theorem unitInversion_ne_zero (d : ℕ) {x : Euclidean d} (hx : x ≠ 0) : unitInversion d x ≠ 0 := by
  intro h
  exact hx ((EuclideanGeometry.inversion_eq_center (by norm_num : (1 : ℝ) ≠ 0)).mp h)

theorem unitInversion_contDiffAt (d : ℕ) {x : Euclidean d} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (unitInversion d) x :=
  contDiffAt_const.inversion contDiffAt_const contDiffAt_id hx

theorem hasFDerivAt_unitInversion (d : ℕ) {x : Euclidean d} (hx : x ≠ 0) :
    HasFDerivAt (unitInversion d)
      (‖x‖ ^ (-2 : ℝ) • ContinuousLinearMap.id ℝ (Euclidean d) +
        (((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ)) • innerSL ℝ x).smulRight x) x := by
  have h := BMCompactPDE.hasFDerivAt_norm_rpow_smul (-2 : ℝ) hx
  convert h using 1
  · funext y
    exact unitInversion_eq_rpow d y
  · norm_num

theorem fderiv_unitInversion_apply (d : ℕ) {x : Euclidean d} (hx : x ≠ 0) (v : Euclidean d) :
    fderiv ℝ (unitInversion d) x v = ‖x‖ ^ (-2 : ℝ) • v +
      ((-2 : ℝ) * ‖x‖ ^ (-4 : ℝ) * inner ℝ x v) • x := by
  rw [(hasFDerivAt_unitInversion d hx).fderiv]
  rfl

theorem kelvinWeight_contDiffAt (d : ℕ) {x : Euclidean d} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (kelvinWeight d) x :=
  (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

theorem hasGradientAt_kelvinWeight (d : ℕ) {x : Euclidean d} (hx : x ≠ 0) :
    HasGradientAt (kelvinWeight d) (((2-(d : ℝ)) * ‖x‖ ^ (-(d : ℝ))) • x) x := by
  have h := BMCompactPDE.hasGradientAt_scalar_norm_rpow (1 : ℝ) (2-(d : ℝ)) hx
  convert h using 1
  · funext y
    simp only [kelvinWeight, BMCompactPDE.radialPowerProfile, one_mul]
  · rw [one_mul, show (2-(d : ℝ))-2 = -(d : ℝ) by ring]

theorem kelvinTransform_contDiffAt (d : ℕ) (u : Euclidean d → ℝ)
    {x : Euclidean d} (hx : x ≠ 0)
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) u (unitInversion d x)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (kelvinTransform d u) x :=
  (kelvinWeight_contDiffAt d hx).mul (hu.comp x (unitInversion_contDiffAt d hx))

theorem kelvinTransform_nonneg (d : ℕ) (u : Euclidean d → ℝ) (hu : ∀ x, 0 ≤ u x)
    (x : Euclidean d) : 0 ≤ kelvinTransform d u x :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg x) _) (hu _)


end HarmonicMeasure.Potential

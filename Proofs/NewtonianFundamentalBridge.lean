module

public import NewtonianClassical
public import NewtonianPointSource
public import PDEFoundation.Analysis.HilbertDictionary

@[expose] public section


/-!
# Exact normalization and the Euclidean scalar fundamental solution

This identifies the native-coordinate scalar profile with the explicit
`c_d`-normalized Newtonian kernel already used by the energy development.
The accepted Hilbert/native dictionary transfers both Lebesgue volume and
the actual coordinate-free Mathlib Laplacian. The resulting identity is
`∫ Φ * (-Δ test) = test 0` for every compact smooth test on the actual
Euclidean space, in every dimension `d >= 3`.

The real value assigned at the pole is a Lebesgue-a.e. representative only;
the extended-valued energy kernel and its infinite diagonal are preserved.
The attributed dictionary is part of the Apache-2.0 Elliptic source port
documented in `NewtonianGreen.lean`.
-/

noncomputable section

open MeasureTheory Metric PDE
open scoped Laplacian

namespace HarmonicMeasure.Potential

theorem newtonianCoefficient_toReal_eq_native (d : ℕ) (hd : 3 ≤ d) :
    (newtonianCoefficient d).toReal = Native.scalarCoefficient d := by
  have hd2 : 2 ≤ d := by omega
  have hvol : volume (ball (0 : Euclidean d) 1) =
      volume (euclideanBall (0 : Vec d) 1) :=
    volume_ball_hilbert_eq_euclideanBall
  unfold newtonianCoefficient Native.scalarCoefficient newtonConst
  simp only [ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    hvol, Nat.cast_sub hd2, Nat.cast_ofNat]
  simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
  ring

theorem newtonianFundamental_toHilbert (d : ℕ) (hd : 3 ≤ d) (x : Vec d) :
    newtonianFundamental d (PDE.Internal.toHilbert x) = Native.scalarFundamental d x := by
  change (newtonianCoefficient d).toReal * ‖x.toHilbertVec‖ ^ (2 - (d : ℝ)) = _
  rw [newtonianCoefficient_toReal_eq_native d hd,
    ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  rfl

theorem integrableOn_newtonianFundamental_ball (d : ℕ) (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (newtonianFundamental d) (ball (0 : Euclidean d) R) := by
  haveI : NeZero d := ⟨by omega⟩
  have hi : IntegrableOn (fun x : Euclidean d => ‖x‖ ^ (2 - (d : ℝ)))
      (ball (0 : Euclidean d) R) := by
    apply (PDE.Internal.integrableOn_norm_rpow_euclideanBall_iff hR).mpr
    linarith
  exact hi.const_mul (newtonianCoefficient d).toReal

theorem integrable_newtonianFundamental_mul (d : ℕ) (hd : 3 ≤ d)
    {h : Euclidean d → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    Integrable (fun y => newtonianFundamental d y * h y) := by
  let T : Vec d ≃L[ℝ] Euclidean d := PDE.Internal.toHilbert
  apply ((PDE.Internal.measurePreserving_toHilbert (d := d)).integrable_comp_emb
    T.toHomeomorph.measurableEmbedding).mp
  change Integrable (fun x : Vec d => newtonianFundamental d (T x) * h (T x))
  have heq : (fun x : Vec d => newtonianFundamental d (T x) * h (T x)) =
      fun x => Native.scalarFundamental d x * h (T x) := by
    funext x
    rw [newtonianFundamental_toHilbert d hd x]
  rw [heq]
  exact Native.integrable_scalarFundamental_mul hd (hh.comp T.continuous)
    (hc.comp_homeomorph T.toHomeomorph)

/-- The literal normalized distributional identity for the same scalar
profile as the energy kernel, using Mathlib's Euclidean Laplacian. -/
theorem integral_newtonianFundamental_neg_laplacian (d : ℕ) (hd : 3 ≤ d)
    {g : Euclidean d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∫ y, newtonianFundamental d y * (-Δ g y) = g 0 := by
  let T : Vec d ≃L[ℝ] Euclidean d := PDE.Internal.toHilbert
  let v : Vec d → ℝ := g ∘ T
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hg.comp T.contDiff
  have hvc : HasCompactSupport v := hgc.comp_homeomorph T.toHomeomorph
  have hpull : v ∘ (T.symm : Euclidean d → Vec d) = g := by
    funext y
    simp only [v, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hlap (x : Vec d) : euclideanCoordLaplacian v x = Δ g (T x) := by
    have h := PDE.Internal.laplacian_comp_toHilbert_symm_apply
      (hv.of_le (by simp)) x
    rw [hpull] at h
    exact h.symm
  have hchange := (PDE.Internal.measurePreserving_toHilbert (d := d)).integral_comp
    T.toHomeomorph.measurableEmbedding
    (fun y : Euclidean d => newtonianFundamental d y * (-Δ g y))
  calc
    (∫ y, newtonianFundamental d y * (-Δ g y)) =
        ∫ x : Vec d, newtonianFundamental d (T x) * (-Δ g (T x)) := hchange.symm
    _ = ∫ x : Vec d, Native.scalarFundamental d x * (-euclideanCoordLaplacian v x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [newtonianFundamental_toHilbert d hd x, hlap x]
    _ = v 0 := Native.integral_scalarFundamental_neg_laplacian hd hv hvc
    _ = g 0 := by simp [v]

end HarmonicMeasure.Potential


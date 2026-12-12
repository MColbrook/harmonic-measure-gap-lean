module

public import HarmonicMeasure.CofactorComparison
public import HarmonicMeasure.Relaxation.Smooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section


/-!
The actual axial integration-by-parts identity. The weight need only be
absolutely continuous on the interval. This includes the Lipschitz cutoffs
in Proposition 5.1, without assuming twice differentiability of the weight.

Attribution: the absolutely-continuous FTC and product integration identity
are Mathlib theorems by Yizheng Zhu. The polynomial derivative is reused from
the previously checked scalar formalization.
-/

noncomputable section
open Set MeasureTheory intervalIntegral
open scoped Topology

namespace HarmonicMeasure.Contact

def axialPrimitive (m : ℕ) (h z : ℝ) : ℝ :=
  (1+h*z/(m : ℝ))^m * (1/z+h-1)

def axialKernel (m : ℕ) (h z : ℝ) : ℝ :=
  h*(1-(1-1/(m : ℝ))*h)*(1+h*z/(m : ℝ))^(m-1)

theorem axialPrimitive_hasDerivAt {m : ℕ} (hm : 1≤m) (h z : ℝ) (hz : z≠0) :
    HasDerivAt (axialPrimitive m h)
      (h*(1+h*z/(m : ℝ))^(m-1)*(1/z+h-1) - (1+h*z/(m : ℝ))^m/z^2) z := by
  have hi0 : HasDerivAt (fun x : ℝ => 1/x) (-1/z^2) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_div (hasDerivAt_id z) hz
  have hi : HasDerivAt (fun x : ℝ => 1/x+h-1) (-1/z^2) z :=
    (hi0.add_const h).sub_const 1
  convert! (Relaxation.comparison_kernel_hasDerivAt hm h z).fun_mul hi using 1 <;>
    first | rfl | ring

theorem axialPrimitive_contDiffOn {m : ℕ} (h : ℝ) {a t : ℝ}
    (ha : 0<a) (hat : a≤t) :
    ContDiffOn ℝ 1 (axialPrimitive m h) (uIcc a t) := by
  have hz : ∀ z ∈ uIcc a t, z≠0 := by
    intro z hzm
    rw [uIcc_of_le hat] at hzm
    exact ne_of_gt (ha.trans_le hzm.1)
  have hC : ContDiff ℝ 1 (fun z : ℝ => (1+h*z/(m : ℝ))^m) := by fun_prop
  have hi : ContDiffOn ℝ 1 (fun z : ℝ => 1/z) (uIcc a t) :=
    contDiffOn_const.div contDiffOn_id hz
  exact hC.contDiffOn.mul ((hi.add contDiffOn_const).sub contDiffOn_const)

theorem axial_radial_identity {m : ℕ} (hm : 1≤m) (h z L D : ℝ) (hz : z≠0) :
    radialIntegrand ((1+h*z/(m : ℝ))^m) (h*(1+h*z/(m : ℝ))^m) L D z =
      deriv (axialPrimitive m h) z * L + axialPrimitive m h z * D +
        axialKernel m h z * L := by
  rw [(axialPrimitive_hasDerivAt hm h z hz).deriv]
  have hf := Relaxation.comparison_kernel_factor hm h z
  unfold radialIntegrand axialPrimitive axialKernel
  rw [hf]
  field_simp [hz]
  <;> ring

theorem axial_integral_identity_away_zero {m : ℕ} (hm : 1≤m)
    (h : ℝ) (L : ℝ → ℝ) {a t : ℝ} (ha : 0<a) (hat : a≤t)
    (hL : AbsolutelyContinuousOnInterval L a t) :
    IntervalIntegrable (fun z => radialIntegrand ((1+h*z/(m : ℝ))^m)
      (h*(1+h*z/(m : ℝ))^m) (L z) (deriv L z) z) volume a t ∧
      (∫ z in a..t, radialIntegrand ((1+h*z/(m : ℝ))^m)
        (h*(1+h*z/(m : ℝ))^m) (L z) (deriv L z) z) =
        axialPrimitive m h t * L t - axialPrimitive m h a * L a +
          ∫ z in a..t, axialKernel m h z * L z := by
  have hp := (axialPrimitive_contDiffOn (m := m) h ha hat).absolutelyContinuousOnInterval
  have hk : Continuous (axialKernel m h) := by unfold axialKernel; fun_prop
  have hik : IntervalIntegrable (fun z => axialKernel m h z * L z) volume a t :=
    (hk.continuousOn.mul hL.continuousOn).intervalIntegrable
  have hip := hp.intervalIntegrable_deriv.mul_continuousOn hL.continuousOn
  have hiL := hL.intervalIntegrable_deriv.continuousOn_mul hp.continuousOn
  have hsum := (hip.add hiL).add hik
  have heq : ∀ z ∈ uIcc a t,
      radialIntegrand ((1+h*z/(m : ℝ))^m) (h*(1+h*z/(m : ℝ))^m)
        (L z) (deriv L z) z =
        deriv (axialPrimitive m h) z * L z + axialPrimitive m h z * deriv L z +
          axialKernel m h z * L z := by
    intro z hz
    rw [uIcc_of_le hat] at hz
    exact axial_radial_identity hm h z (L z) (deriv L z) (ne_of_gt (ha.trans_le hz.1))
  constructor
  · exact (intervalIntegrable_congr (fun z hz => heq z (uIoc_subset_uIcc hz))).2 hsum
  · calc
      (∫ z in a..t, radialIntegrand ((1+h*z/(m : ℝ))^m)
          (h*(1+h*z/(m : ℝ))^m) (L z) (deriv L z) z) =
          ∫ z in a..t, deriv (axialPrimitive m h) z * L z +
            axialPrimitive m h z * deriv L z + axialKernel m h z * L z :=
        integral_congr heq
      _ = (∫ z in a..t, deriv (axialPrimitive m h) z * L z +
          axialPrimitive m h z * deriv L z) + ∫ z in a..t, axialKernel m h z * L z :=
        intervalIntegral.integral_add (hip.add hiL) hik
      _ = _ := by rw [hp.integral_deriv_mul_eq_sub hL]


end HarmonicMeasure.Contact

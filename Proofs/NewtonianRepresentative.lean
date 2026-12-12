module

public import NewtonianWeakPotential
public import NewtonianEquilibrium

@[expose] public section


/-!
# Actual local integrability and the extended Newtonian potential

The real Bochner representative is identified with the toReal of the actual
extended-valued potential only almost everywhere for Lebesgue volume. The
pointwise theorem explicitly requires no atom at the evaluation point and
integrability. No pointwise identity for arbitrary atomic source measures is
asserted. These distinctions retain the infinite diagonal in Newtonian energy.
-/

noncomputable section

open MeasureTheory Metric Filter Set
open scoped ENNReal Laplacian

namespace HarmonicMeasure.Potential

theorem integrableOn_realNewtonianPotential_ball (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {R : ℝ} (hR : 0 < R) :
    IntegrableOn (realNewtonianPotential d μ) (ball (0 : Euclidean d) R) := by
  let b : Euclidean d → ℝ := (ball (0 : Euclidean d) R).indicator (fun _ => 1)
  have hbm : Measurable b := measurable_const.indicator measurableSet_ball
  have hb (x : Euclidean d) : ‖b x‖ ≤ 1 := by
    by_cases hx : x ∈ ball (0 : Euclidean d) R <;> simp [b, hx]
  have hz (x : Euclidean d) (hx : x ∉ ball (0 : Euclidean d) R) : b x = 0 :=
    indicator_of_notMem hx _
  have hj := integrable_newtonian_kernel_mul_of_bounded_support d hd μ hbm
    (by norm_num : (0 : ℝ) ≤ 1) hb hR hz hM hμ
  have heq : (fun x => ∫ y, newtonianFundamental d (x - y) * b x ∂μ) =
      (ball (0 : Euclidean d) R).indicator (realNewtonianPotential d μ) := by
    funext x
    by_cases hx : x ∈ ball (0 : Euclidean d) R
    · simp only [b, indicator_of_mem hx, mul_one, realNewtonianPotential]
    · simp only [b, indicator_of_notMem hx, mul_zero, integral_zero]
  apply (integrable_indicator_iff measurableSet_ball).mp
  rw [← heq]
  exact hj.integral_prod_left

theorem locallyIntegrable_realNewtonianPotential (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    LocallyIntegrable (realNewtonianPotential d μ) := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : Euclidean d => ‖x‖) continuous_norm.continuousOn
  let R : ℝ := |B| + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  apply (integrableOn_realNewtonianPotential_ball d hd μ hM hμ hR).mono_set
  intro x hx
  rw [mem_ball_zero_iff]
  have hb : ‖x‖ ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB x hx
  dsimp only [R]
  linarith [le_abs_self B]

theorem ae_integrable_newtonianFundamental_source (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    ∀ᵐ x ∂volume, Integrable (fun y => newtonianFundamental d (x - y)) μ := by
  have hall : ∀ᵐ x : Euclidean d ∂volume, ∀ N : ℕ,
      x ∈ ball (0 : Euclidean d) ((N : ℝ) + 1) →
        Integrable (fun y => newtonianFundamental d (x - y)) μ := by
    apply ae_all_iff.mpr
    intro N
    let R : ℝ := (N : ℝ) + 1
    let b : Euclidean d → ℝ := (ball (0 : Euclidean d) R).indicator (fun _ => 1)
    have hbm : Measurable b := measurable_const.indicator measurableSet_ball
    have hb (x : Euclidean d) : ‖b x‖ ≤ 1 := by
      by_cases hx : x ∈ ball (0 : Euclidean d) R <;> simp [b, hx]
    have hz (x : Euclidean d) (hx : x ∉ ball (0 : Euclidean d) R) : b x = 0 :=
      indicator_of_notMem hx _
    have hR : 0 < R := by dsimp only [R]; positivity
    have hj := integrable_newtonian_kernel_mul_of_bounded_support d hd μ hbm
      (by norm_num : (0 : ℝ) ≤ 1) hb hR hz hM hμ
    filter_upwards [hj.prod_right_ae] with x hx hxb
    change x ∈ ball (0 : Euclidean d) R at hxb
    simpa only [b, indicator_of_mem hxb, mul_one] using hx
  filter_upwards [hall] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  apply hx N
  rw [mem_ball_zero_iff]
  linarith

/-- Even an atomic finite source has zero singleton mass at volume-a.e.
evaluation point. The exceptional set is proved countable. -/
theorem volume_ae_measure_singleton_eq_zero (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [SFinite μ] :
    ∀ᵐ x : Euclidean d ∂volume, μ {x} = 0 := by
  haveI : NeZero d := ⟨by omega⟩
  have hc : Set.Countable {x : Euclidean d | 0 < μ {x}} := by
    simpa using
      (Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id)
  filter_upwards [hc.ae_notMem volume] with x hx
  exact le_antisymm (le_of_not_gt hx) bot_le

theorem newtonianKernel_ne_top_of_ne (d : ℕ) (hd : 3 ≤ d)
    {x y : Euclidean d} (hxy : x ≠ y) : newtonianKernel d x y ≠ ∞ := by
  rw [newtonianKernel_eq, div_eq_mul_inv]
  apply ENNReal.mul_ne_top (newtonianCoefficient_ne_top d hd)
  apply ENNReal.inv_ne_top.mpr
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))).ne'

theorem ofReal_fundamental_eq_kernel_of_ne (d : ℕ) (hd : 3 ≤ d)
    {x y : Euclidean d} (hxy : x ≠ y) :
    ENNReal.ofReal (newtonianFundamental d (x - y)) = newtonianKernel d x y := by
  have h := newtonianFundamental_eq_kernel_toReal d hd (sub_ne_zero.mpr hxy)
  have hk : newtonianKernel d (x - y) 0 = newtonianKernel d x y := by
    rw [newtonianKernel_eq, newtonianKernel_eq, sub_zero]
  rw [h, hk]
  exact ENNReal.ofReal_toReal (newtonianKernel_ne_top_of_ne d hd hxy)

/-- A pointwise comparison with explicit necessary hypotheses. -/
theorem ofReal_realNewtonianPotential_eq_of_no_atom (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) (x : Euclidean d)
    (hnoatom : μ {x} = 0)
    (hi : Integrable (fun y => newtonianFundamental d (x - y)) μ) :
    ENNReal.ofReal (realNewtonianPotential d μ x) = newtonianPotential d μ x := by
  have hae : ∀ᵐ y ∂μ, y ≠ x := by
    apply ae_iff.mpr
    simpa using hnoatom
  change ENNReal.ofReal (∫ y, newtonianFundamental d (x - y) ∂μ) =
    ∫⁻ y, newtonianKernel d x y ∂μ
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun y => newtonianFundamental_nonneg d (x - y)))]
  apply lintegral_congr_ae
  filter_upwards [hae] with y hy
  exact ofReal_fundamental_eq_kernel_of_ne d hd hy.symm

theorem ae_ofReal_realNewtonianPotential_eq (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    (fun x => ENNReal.ofReal (realNewtonianPotential d μ x)) =ᵐ[volume]
      newtonianPotential d μ := by
  filter_upwards [ae_integrable_newtonianFundamental_source d hd μ hM hμ,
    volume_ae_measure_singleton_eq_zero d hd μ] with x hi hx
  exact ofReal_realNewtonianPotential_eq_of_no_atom d hd μ x hx hi

theorem ae_realNewtonianPotential_eq_toReal (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    realNewtonianPotential d μ =ᵐ[volume] fun x => (newtonianPotential d μ x).toReal := by
  filter_upwards [ae_ofReal_realNewtonianPotential_eq d hd μ hM hμ] with x hx
  rw [← hx, ENNReal.toReal_ofReal (realNewtonianPotential_nonneg d μ x)]

/-- The weak PDE for the actual extended-valued Newtonian potential, with
its real representative and all pairings proved integrable. -/
theorem newtonianPotential_toReal_weak_equation (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {g : Euclidean d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hc : HasCompactSupport g) :
    Integrable (fun x => (newtonianPotential d μ x).toReal * (-Δ g x)) ∧
      (∫ x, (newtonianPotential d μ x).toReal * (-Δ g x)) = ∫ y, g y ∂μ := by
  have hw := realNewtonianPotential_weak_equation d hd μ hM hμ hg hc
  have heq : (fun x => realNewtonianPotential d μ x * (-Δ g x)) =ᵐ[volume]
      fun x => (newtonianPotential d μ x).toReal * (-Δ g x) := by
    filter_upwards [ae_realNewtonianPotential_eq_toReal d hd μ hM hμ] with x hx
    rw [hx]
  exact ⟨hw.1.congr heq, (integral_congr_ae heq.symm).trans hw.2⟩

end HarmonicMeasure.Potential


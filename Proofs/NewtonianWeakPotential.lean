module

public import NewtonianTranslated
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-!
# Actual finite-measure Newtonian potentials and their weak equation

The source is an actual finite measure with a proved bounded support. Product
integrability is derived from a uniform translated local-L1 majorant. The
weak equation uses Bochner Fubini and the literal translated point-source
identity. No potential/PDE identity is an assumed object field.
-/

noncomputable section

open MeasureTheory Metric Filter Set InnerProductSpace
open scoped ENNReal Laplacian

namespace HarmonicMeasure.Potential

/-- The literal real Bochner representative. For atomic source measures this
need not pointwise equal the toReal of the extended-valued potential. Such
identification requires separate a.e., no-atom and integrability arguments. -/
def realNewtonianPotential (d : ℕ) (μ : Measure (Euclidean d)) (x : Euclidean d) : ℝ :=
  ∫ y, newtonianFundamental d (x - y) ∂μ

theorem realNewtonianPotential_nonneg (d : ℕ) (μ : Measure (Euclidean d))
    (x : Euclidean d) : 0 ≤ realNewtonianPotential d μ x :=
  integral_nonneg (fun y => newtonianFundamental_nonneg d (x - y))

theorem measurable_newtonianFundamental (d : ℕ) : Measurable (newtonianFundamental d) :=
  measurable_const.mul (measurable_norm.pow_const _)

/-- Translating an actual integrable kernel in its volume variable preserves
the finite integral uniformly over every finite source measure. -/
theorem integrable_difference_kernel (d : ℕ) (μ : Measure (Euclidean d))
    [IsFiniteMeasure μ] {k : Euclidean d → ℝ} (hkm : Measurable k)
    (hki : Integrable k) :
    Integrable (fun z : Euclidean d × Euclidean d => k (z.1 - z.2)) (volume.prod μ) := by
  have hm : Measurable (fun z : Euclidean d × Euclidean d => k (z.1 - z.2)) :=
    hkm.comp (measurable_fst.sub measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ z : Euclidean d × Euclidean d, ‖k (z.1 - z.2)‖ₑ ∂(volume.prod μ)) < ∞
  rw [lintegral_prod_symm
    (fun z : Euclidean d × Euclidean d => ‖k (z.1 - z.2)‖ₑ) hm.enorm.aemeasurable]
  have heq (y : Euclidean d) :
      (∫⁻ x, ‖k (x - y)‖ₑ) = ∫⁻ x, ‖k x‖ₑ :=
    lintegral_sub_right_eq_self (fun x => ‖k x‖ₑ) y
  simp_rw [heq]
  rw [lintegral_const]
  exact ENNReal.mul_lt_top hki.hasFiniteIntegral (measure_lt_top μ univ)

/-- Genuine joint absolute integrability, with the actual uniform local-L1
majorant constructed on one larger ball. -/
theorem integrable_newtonian_kernel_mul_of_bounded_support
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {h : Euclidean d → ℝ} (hm : Measurable h)
    {H R M : ℝ} (hH0 : 0 ≤ H) (hH : ∀ x, ‖h x‖ ≤ H)
    (hR : 0 < R) (hzero : ∀ x, x ∉ ball (0 : Euclidean d) R → h x = 0)
    (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    Integrable (fun z : Euclidean d × Euclidean d =>
      newtonianFundamental d (z.1 - z.2) * h z.1) (volume.prod μ) := by
  let S := R + M
  have hS : 0 < S := add_pos hR hM
  let k : Euclidean d → ℝ := (ball (0 : Euclidean d) S).indicator (newtonianFundamental d)
  have hkm : Measurable k := (measurable_newtonianFundamental d).indicator measurableSet_ball
  have hki : Integrable k :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_newtonianFundamental_ball d hd hS)
  have hk0 (x : Euclidean d) : 0 ≤ k x := by
    by_cases hx : x ∈ ball (0 : Euclidean d) S
    · simpa only [k, indicator_of_mem hx] using newtonianFundamental_nonneg d x
    · simp only [k, indicator_of_notMem hx, le_refl]
  have hdom := (integrable_difference_kernel d μ hkm hki).const_mul H
  have hfm : Measurable (fun z : Euclidean d × Euclidean d =>
      newtonianFundamental d (z.1 - z.2) * h z.1) :=
    ((measurable_newtonianFundamental d).comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_fst)
  refine hdom.mono' hfm.aestronglyMeasurable ?_
  have hsource : ∀ᵐ z : Euclidean d × Euclidean d ∂(volume.prod μ), ‖z.2‖ ≤ M :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_snd.norm measurable_const)).2
      (Eventually.of_forall (fun _ => hμ))
  filter_upwards [hsource] with z hz
  rcases z with ⟨x, y⟩
  by_cases hx : x ∈ ball (0 : Euclidean d) R
  · have hxy : x - y ∈ ball (0 : Euclidean d) S := by
      rw [mem_ball_zero_iff]
      have hxn := mem_ball_zero_iff.mp hx
      exact (norm_sub_le x y).trans_lt (by dsimp only [S]; linarith)
    have hk : k (x - y) = newtonianFundamental d (x - y) := indicator_of_mem hxy _
    calc
      ‖newtonianFundamental d (x - y) * h x‖ =
          newtonianFundamental d (x - y) * ‖h x‖ := by
        rw [norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (newtonianFundamental_nonneg d (x - y))]
      _ ≤ newtonianFundamental d (x - y) * H :=
        mul_le_mul_of_nonneg_left (hH x) (newtonianFundamental_nonneg d (x - y))
      _ = H * k (x - y) := by rw [hk]; ring
  · rw [hzero x hx, mul_zero, norm_zero]
    exact mul_nonneg hH0 (hk0 _)

theorem integrable_newtonian_kernel_mul_test (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {h : Euclidean d → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    Integrable (fun z : Euclidean d × Euclidean d =>
      newtonianFundamental d (z.1 - z.2) * h z.1) (volume.prod μ) := by
  obtain ⟨H, hH⟩ := hh.bounded_above_of_compact_support hc
  have hH0 : 0 ≤ H := (norm_nonneg (h 0)).trans (hH 0)
  obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
    (f := fun x : Euclidean d => ‖x‖) continuous_norm.continuousOn
  let R : ℝ := |B| + 1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hzero (x : Euclidean d) (hx : x ∉ ball (0 : Euclidean d) R) : h x = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hxt
    have hb : ‖x‖ ≤ B := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hB x hxt
    apply hx
    rw [mem_ball_zero_iff]
    dsimp only [R]
    linarith [le_abs_self B]
  exact integrable_newtonian_kernel_mul_of_bounded_support d hd μ hh.measurable
    hH0 hH hR hzero hM hμ

theorem continuous_euclidean_laplacian_test (d : ℕ) {g : Euclidean d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Continuous (Δ g) := by
  let T : PDE.Vec d ≃L[ℝ] Euclidean d := PDE.Internal.toHilbert
  let v : PDE.Vec d → ℝ := g ∘ T
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hg.comp T.contDiff
  have hpull : v ∘ (T.symm : Euclidean d → PDE.Vec d) = g := by
    funext y
    simp only [v, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have heq : (PDE.euclideanCoordLaplacian v) ∘ T.symm = Δ g := by
    funext y
    have h := PDE.Internal.euclideanCoordLaplacian_eq_laplacian_comp_toHilbert_symm
      (hv.of_le (by simp)) y
    rw [hpull] at h
    exact h
  rw [← heq]
  exact (Native.continuous_laplacian_test hv).comp T.symm.continuous

theorem hasCompactSupport_euclidean_laplacian_test (d : ℕ) {g : Euclidean d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) : HasCompactSupport (Δ g) := by
  let T : PDE.Vec d ≃L[ℝ] Euclidean d := PDE.Internal.toHilbert
  let v : PDE.Vec d → ℝ := g ∘ T
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hg.comp T.contDiff
  have hvc : HasCompactSupport v := hc.comp_homeomorph T.toHomeomorph
  have hpull : v ∘ (T.symm : Euclidean d → PDE.Vec d) = g := by
    funext y
    simp only [v, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have heq : (PDE.euclideanCoordLaplacian v) ∘ T.symm = Δ g := by
    funext y
    have h := PDE.Internal.euclideanCoordLaplacian_eq_laplacian_comp_toHilbert_symm
      (hv.of_le (by simp)) y
    rw [hpull] at h
    exact h
  rw [← heq]
  exact (Native.hasCompactSupport_laplacian_test hvc).comp_homeomorph T.symm.toHomeomorph

/-- The weak PDE for the actual potential of every finite boundedly supported
source measure. Both pairing integrability and the identity are concluded. -/
theorem realNewtonianPotential_weak_equation (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {M : ℝ} (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {g : Euclidean d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    Integrable (fun x => realNewtonianPotential d μ x * (-Δ g x)) ∧
      (∫ x, realNewtonianPotential d μ x * (-Δ g x)) = ∫ y, g y ∂μ := by
  have hjoint := integrable_newtonian_kernel_mul_test d hd μ hM hμ
    (continuous_euclidean_laplacian_test d hg).neg
    (hasCompactSupport_euclidean_laplacian_test d hg hgc).neg
  have heq : (fun x => ∫ y, newtonianFundamental d (x - y) * (-Δ g x) ∂μ) =
      fun x => realNewtonianPotential d μ x * (-Δ g x) := by
    funext x
    simp only [realNewtonianPotential, integral_mul_const]
  constructor
  · rw [← heq]
    exact hjoint.integral_prod_left
  · calc
      (∫ x, realNewtonianPotential d μ x * (-Δ g x)) =
          ∫ x, ∫ y, newtonianFundamental d (x - y) * (-Δ g x) ∂μ := by rw [heq]
      _ = ∫ y, (∫ x, newtonianFundamental d (x - y) * (-Δ g x)) ∂μ :=
        integral_integral_swap hjoint
      _ = ∫ y, g y ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact integral_translated_newtonianFundamental_neg_laplacian d hd hg hgc y

end HarmonicMeasure.Potential


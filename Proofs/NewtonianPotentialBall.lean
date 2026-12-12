module

public import NewtonianBallGrowth
public import NewtonianCompactPotential

@[expose] public section


/-!
# Actual quadratic mass growth of a finite compact-source Newtonian potential

The bound is derived by joint absolute integrability, Fubini, translation
invariance, and the proved exact ball-integral scaling of the actual kernel.
The comparison to the extended potential uses only its proved volume-a.e.
representative identity; it makes no false pointwise assertion at atoms.
-/

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal

namespace HarmonicMeasure.Potential

def newtonianUnitBallIntegral (d : ℕ) : ℝ :=
  ∫ x in ball (0 : Euclidean d) 1, newtonianFundamental d x

theorem newtonianUnitBallIntegral_nonneg (d : ℕ) : 0 ≤ newtonianUnitBallIntegral d :=
  integral_nonneg (fun x => newtonianFundamental_nonneg d x)

theorem integral_realNewtonianPotential_ball_le (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    (∫ x in ball (0 : Euclidean d) R, realNewtonianPotential d μ x) ≤
      (μ univ).toReal * (R + M) ^ 2 * newtonianUnitBallIntegral d := by
  let h : Euclidean d → ℝ := (ball (0 : Euclidean d) R).indicator (fun _ => 1)
  have hm : Measurable h := measurable_const.indicator measurableSet_ball
  have hnorm (x : Euclidean d) : ‖h x‖ ≤ 1 := by
    by_cases hx : x ∈ ball (0 : Euclidean d) R <;> simp [h, hx]
  have hjoint := integrable_newtonian_kernel_mul_of_bounded_support d hd μ hm
    zero_le_one hnorm hR (fun x hx => indicator_of_notMem hx _) hM hμ
  let S : ℝ := R + M
  have hS : 0 < S := add_pos hR hM
  let k : Euclidean d → ℝ := (ball (0 : Euclidean d) S).indicator (newtonianFundamental d)
  have hkm : Measurable k := (measurable_newtonianFundamental d).indicator measurableSet_ball
  have hki : Integrable k :=
    (integrable_indicator_iff measurableSet_ball).2 (integrableOn_newtonianFundamental_ball d hd hS)
  have hk0 (x : Euclidean d) : 0 ≤ k x := by
    by_cases hx : x ∈ ball (0 : Euclidean d) S
    · simpa only [k, indicator_of_mem hx] using newtonianFundamental_nonneg d x
    · simp only [k, indicator_of_notMem hx, le_refl]
  have hdom := integrable_difference_kernel d μ hkm hki
  have hsource : ∀ᵐ z : Euclidean d × Euclidean d ∂(volume.prod μ), ‖z.2‖ ≤ M :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_snd.norm measurable_const)).2
      (Eventually.of_forall (fun _ => hμ))
  have hle : ∀ᵐ z : Euclidean d × Euclidean d ∂(volume.prod μ),
      newtonianFundamental d (z.1 - z.2) * h z.1 ≤ k (z.1 - z.2) := by
    filter_upwards [hsource] with z hz
    by_cases hx : z.1 ∈ ball (0 : Euclidean d) R
    · have hxy : z.1 - z.2 ∈ ball (0 : Euclidean d) S := by
        rw [mem_ball_zero_iff]
        have hxn := mem_ball_zero_iff.mp hx
        exact (norm_sub_le z.1 z.2).trans_lt (by dsimp only [S]; linarith)
      simp only [h, k, indicator_of_mem hx, indicator_of_mem hxy, mul_one, le_refl]
    · simp only [h, indicator_of_notMem hx, mul_zero]
      exact hk0 _
  have hleft : (∫ z, newtonianFundamental d (z.1 - z.2) * h z.1 ∂(volume.prod μ)) =
      ∫ x in ball (0 : Euclidean d) R, realNewtonianPotential d μ x := by
    rw [integral_prod _ hjoint]
    have he : (fun x => ∫ y, newtonianFundamental d (x - y) * h x ∂μ) =
        (ball (0 : Euclidean d) R).indicator (realNewtonianPotential d μ) := by
      funext x
      rw [integral_mul_const]
      by_cases hx : x ∈ ball (0 : Euclidean d) R <;> simp [h, hx, realNewtonianPotential]
    rw [he, integral_indicator measurableSet_ball]
  have hright : (∫ z, k (z.1 - z.2) ∂(volume.prod μ)) =
      (μ univ).toReal * (R + M) ^ 2 * newtonianUnitBallIntegral d := by
    rw [integral_prod_symm _ hdom]
    have ht (y : Euclidean d) : (∫ x, k (x - y)) = ∫ x, k x := by
      simpa only [sub_eq_add_neg] using integral_add_right_eq_self k (-y)
    simp_rw [ht]
    rw [integral_const]
    change (μ univ).toReal * (∫ x, k x) = _
    rw [integral_indicator measurableSet_ball, integral_newtonianFundamental_ball_scale d hS]
    dsimp only [newtonianUnitBallIntegral, S]
    ring
  rw [← hleft, ← hright]
  exact integral_mono_ae hjoint hdom hle

/-- The same actual bound for the ENNReal potential's Lebesgue representative. -/
theorem integral_newtonianPotential_toReal_ball_le (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    {R M : ℝ} (hR : 0 < R) (hM : 0 < M) (hμ : ∀ᵐ y ∂μ, ‖y‖ ≤ M) :
    (∫ x in ball (0 : Euclidean d) R, (newtonianPotential d μ x).toReal) ≤
      (μ univ).toReal * (R + M) ^ 2 * newtonianUnitBallIntegral d := by
  have he : (∫ x in ball (0 : Euclidean d) R, realNewtonianPotential d μ x) =
      ∫ x in ball (0 : Euclidean d) R, (newtonianPotential d μ x).toReal :=
    integral_congr_ae (ae_restrict_of_ae
      (ae_realNewtonianPotential_eq_toReal d hd μ hM hμ))
  rw [← he]
  exact integral_realNewtonianPotential_ball_le d hd μ hR hM hμ

/-- Compact support supplies one actual finite radius bound, valid for every
center and every positive ball radius. -/
theorem exists_quadratic_ball_bound_newtonianPotential_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (a : Euclidean d) (R : ℝ), 0 < R →
      (∫ x in ball a R, ‖(newtonianPotential d μ x).toReal‖) ≤
        (μ univ).toReal * (R + ‖a‖ + M) ^ 2 * newtonianUnitBallIntegral d := by
  obtain ⟨M, hM, hsource⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  refine ⟨M, hM, ?_⟩
  intro a R hR
  let T : ℝ := R + ‖a‖
  have hT : 0 < T := by dsimp [T]; positivity
  have hsubset : ball a R ⊆ ball (0 : Euclidean d) T := by
    intro x hx
    rw [mem_ball_zero_iff]
    have hxa : ‖x - a‖ < R := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
    have hnorm : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - a) a
    dsimp [T]
    linarith
  have hloc : LocallyIntegrable (fun x => (newtonianPotential d μ x).toReal) :=
    locallyIntegrable_newtonianPotential_toReal_of_compact_source d hd μ K hK hμ
  have hint : IntegrableOn (fun x => (newtonianPotential d μ x).toReal)
      (ball (0 : Euclidean d) T) :=
    (hloc.integrableOn_isCompact (isCompact_closedBall (0 : Euclidean d) T)).mono_set
      Metric.ball_subset_closedBall
  have hmono : (∫ x in ball a R, (newtonianPotential d μ x).toReal) ≤
      ∫ x in ball (0 : Euclidean d) T, (newtonianPotential d μ x).toReal :=
    integral_mono_measure (Measure.restrict_mono hsubset le_rfl)
      (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) hint
  simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg, T] using
    hmono.trans (integral_newtonianPotential_toReal_ball_le d hd μ hT hM hsource)

end HarmonicMeasure.Potential


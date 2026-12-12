module

public import PDEFoundation.Analysis.HilbertBallFluxOrigin
public import PDEFoundation.Analysis.HilbertBallAverage
public import PDEFoundation.Analysis.HilbertDictionary
public import DistributionHarmonicConvolution

@[expose] public section


/-!
# Actual mean values and expanding-ball uniqueness

The mean-value proof below is extracted, without changing its mathematical
hypotheses or proof body, from Scott Armstrong, Tuomo Kuusi and Amélie Loher,
EllipticRegularityLean, commit 1e29da02bcc6e3c2359a5b8e0559e76d02ec4002,
PDEFoundation/PDE/HarmonicGradientOscillationSmooth.lean and the exact
ball-average dictionary in PDEFoundation/PDE/HarmonicEnergySmooth.lean.
Namespace and theorem names are adapted; the mathematical proofs are retained.
Apache-2.0;
see the full license and source manifest in the private harmonic port.
Only the ball-flux/ball-average import closure is used here; the unrelated
H1 gradient-oscillation results from the original file are not imported.
-/

noncomputable section
open PDE MeasureTheory Metric Set
open Filter
open scoped Laplacian Topology

namespace HarmonicMeasure.Potential
variable {d : ℕ}

theorem native_integralAverage_eq_hilbert
    (f : Vec d → ℝ) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    integralAverage (euclideanBall z r) f =
      (volume (Metric.ball (Internal.toHilbert z) r)).toReal⁻¹ *
        ∫ y in Metric.ball (Internal.toHilbert z) r,
          f (Internal.toHilbert.symm y) := by
  have hpre := Internal.preimage_ball_toHilbert z hr
  have hvol : volume (euclideanBall z r) =
      volume (Metric.ball (Internal.toHilbert z) r) := by
    rw [← hpre]
    exact Internal.measurePreserving_toHilbert.measure_preimage
      measurableSet_ball.nullMeasurableSet
  have hint : ∫ x in euclideanBall z r, f x =
      ∫ y in Metric.ball (Internal.toHilbert z) r,
        f (Internal.toHilbert.symm y) := by
    rw [← hpre]
    have h := Internal.measurePreserving_toHilbert.setIntegral_preimage_emb
      Internal.toHilbert.toHomeomorph.measurableEmbedding
      (fun y : HilbertVec d => f (Internal.toHilbert.symm y))
      (Metric.ball (Internal.toHilbert z) r)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  unfold integralAverage
  rw [hvol, hint]


theorem native_smooth_harmonic_mean_value [NeZero d]
    (hd : 2 ≤ d) {v : Vec d → ℝ} (hv : ContDiff ℝ 2 v)
    {z : Vec d} {R r : ℝ} (hR : 0 < R)
    (hharm : ∀ y ∈ euclideanBall z R, euclideanCoordLaplacian v y = 0)
    (hr : 0 < r) (hrR : r < R) :
    integralAverage (euclideanBall z r) v = v z := by
  let w : HilbertVec d → ℝ := v ∘ Internal.toHilbert.symm
  have hw : ContDiff ℝ 2 w := hv.comp Internal.toHilbert.symm.contDiff
  have hflux : ∀ s ∈ Ioo (0 : ℝ) R,
      Internal.sphereFlux (Internal.toHilbert z) s w = 0 := by
    intro s hs
    have hgreen := Internal.weightedSphereFlux_eq_integral_ball_laplacian_of_two_le
      hd hw (Internal.toHilbert z) hs.1 hs.2
    have hlap : ∀ y ∈ Metric.ball (Internal.toHilbert z) s, Δ w y = 0 := by
      intro y hy
      rw [← Internal.euclideanCoordLaplacian_eq_laplacian_comp_toHilbert_symm hv]
      apply hharm
      rw [← Internal.preimage_ball_toHilbert z hR]
      exact Metric.ball_subset_ball (le_of_lt hs.2) hy
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball hlap] at hgreen
    simp only [integral_zero] at hgreen
    exact (mul_eq_zero.mp hgreen).resolve_left
      (pow_ne_zero _ (ne_of_gt hs.1))
  have hsphere : ∀ s ∈ Ico (0 : ℝ) R,
      Internal.sphereAverage (Internal.toHilbert z) s w = w (Internal.toHilbert z) :=
    Internal.sphereAverage_eq_center_of_flux_zero (hw.of_le (by norm_num)) _ hflux
  rw [native_integralAverage_eq_hilbert v z hr]
  change (volume (Metric.ball (Internal.toHilbert z) r)).toReal⁻¹ *
    ∫ y in Metric.ball (Internal.toHilbert z) r, w y = v z
  rw [Internal.normalizedIntegral_metricBall_eq_radialSphereAverage hw.continuous _ hr]
  have hsphere' : ∀ s ∈ Ioc (0 : ℝ) r,
      Internal.sphereAverage (Internal.toHilbert z) s w = v z := by
    intro s hs
    simpa only [w, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] using
      hsphere s ⟨hs.1.le, hs.2.trans_lt hrR⟩
  have hcongr : (∫ s in (0 : ℝ)..r, s ^ (d - 1) *
      Internal.sphereAverage (Internal.toHilbert z) s w) =
      ∫ s in (0 : ℝ)..r, s ^ (d - 1) * v z := by
    apply intervalIntegral.integral_congr
    intro s hs
    by_cases hs0 : s = 0
    · have hdsub : d - 1 ≠ 0 := by omega
      simp [hs0, hdsub, w]
    · have hsle : 0 ≤ s ∧ s ≤ r := by simpa [hr.le] using hs
      dsimp
      have heq := hsphere' s ⟨lt_of_le_of_ne hsle.1 (Ne.symm hs0), hsle.2⟩
      simpa only [Internal.toHilbert_apply] using congrArg (fun c => s ^ (d - 1) * c) heq
  rw [hcongr, intervalIntegral.integral_mul_const, integral_pow]
  have hd1 : 1 ≤ d := by omega
  simp only [zero_pow (NeZero.ne d), Nat.sub_add_cancel hd1,
    Nat.cast_sub hd1, Nat.cast_one]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  field_simp [hd0]
  ring


/-- The norm of a genuine arithmetic average is bounded by the average norm. -/
theorem norm_native_integralAverage_le (U : Set (Vec d)) (v : Vec d → ℝ) :
    ‖integralAverage U v‖ ≤ integralAverage U (fun y => ‖v y‖) := by
  unfold integralAverage
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- A genuine global smooth harmonic function whose absolute ball averages
vanish at infinity is identically zero. The mean-value theorem supplies the
pointwise bound; harmonicity or a representative is not inferred from an axiom. -/
theorem smooth_harmonic_eq_zero_of_average_norm_tendsto
    (hd : 2 ≤ d) {v : Vec d → ℝ} (hv : ContDiff ℝ 2 v)
    (hharm : ∀ y, euclideanCoordLaplacian v y = 0)
    (hlim : ∀ x : Vec d, Tendsto (fun r : ℝ =>
      integralAverage (euclideanBall x r) (fun y => ‖v y‖)) atTop (𝓝 0)) :
    ∀ x, v x = 0 := by
  let : NeZero d := ⟨by omega⟩
  intro x
  have hbound (r : ℝ) (hr : 0 < r) :
      ‖v x‖ ≤ integralAverage (euclideanBall x r) (fun y => ‖v y‖) := by
    have hmean := native_smooth_harmonic_mean_value hd hv
      (z := x) (R := r + 1) (by linarith) (fun y _ => hharm y) hr (by linarith)
    rw [← hmean]
    exact norm_native_integralAverage_le _ _
  have hevent : ∀ᶠ r : ℝ in atTop,
      ‖v x‖ ≤ integralAverage (euclideanBall x r) (fun y => ‖v y‖) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact hbound r hr
  have hn : ‖v x‖ ≤ 0 := ge_of_tendsto (hlim x) hevent
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

end HarmonicMeasure.Potential



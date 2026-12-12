module

public import CompactConvolutionGrowth
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

@[expose] public section


/-!
# Actual L1 Liouville uniqueness

The hypothesis is the literal vanishing distributional Laplacian, together
with an actual expanding-ball first-moment limit. Smooth compact convolution
is shown to vanish by its genuine mean value property. Mathlib's almost
everywhere normalized-bump approximate identity then recovers the original
locally integrable function. No harmonic representative, H1 regularity, or
pointwise convergence assumption is supplied as a field.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Convolution Topology

namespace HarmonicMeasure.Potential

/-- Compact smoothing preserves vanishing normalized first moments, in the
quantitative form needed by the actual mean-value theorem. -/
theorem eventually_native_average_norm_convolution_le {d : ℕ}
    {K w : PDE.Vec d → ℝ} (hK : Continuous K) (hcK : HasCompactSupport K)
    (hw : LocallyIntegrable w) (a : PDE.Vec d) :
    ∀ᶠ n : ℕ in atTop,
      PDE.integralAverage (PDE.euclideanBall a ((n : ℝ) + 1))
          (fun x => ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖) ≤
        ((∫ y, ‖K y‖) * (2 : ℝ) ^ d) *
          PDE.integralAverage (PDE.euclideanBall 0 (2 * ((n : ℝ) + 1)))
            (fun x => ‖w x‖) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_integral_norm_compact_convolution_ball_bound hK hcK hw
  have hlarge : ∀ᶠ n : ℕ in atTop, PDE.vecEuclideanNorm a + C ≤ (n : ℝ) + 1 := by
    have hn := (tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
        (eventually_ge_atTop (PDE.vecEuclideanNorm a + C))
    filter_upwards [hn] with n hn
    linarith
  filter_upwards [hlarge] with n hn
  let R : ℝ := (n : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have h2R : 0 < 2 * R := by positivity
  have hnorma : 0 ≤ PDE.vecEuclideanNorm a := by
    rw [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact norm_nonneg _
  have hsmall : 0 ≤ R + PDE.vecEuclideanNorm a + C := by positivity
  have hsubset : PDE.euclideanBall (0 : PDE.Vec d) (R + PDE.vecEuclideanNorm a + C) ⊆
      PDE.euclideanBall 0 (2 * R) :=
    PDE.euclideanBall_mono hsmall (by dsimp [R]; linarith)
  have hwi : IntegrableOn (fun x => ‖w x‖) (PDE.euclideanBall 0 (2 * R)) :=
    ((hw.integrableOn_isCompact (PDE.isCompact_euclideanClosedBall 0 h2R.le)).mono_set
      (PDE.euclideanBall_subset_euclideanClosedBall 0 (2 * R))).norm
  have hmono : (∫ x in PDE.euclideanBall 0 (R + PDE.vecEuclideanNorm a + C), ‖w x‖) ≤
      ∫ x in PDE.euclideanBall 0 (2 * R), ‖w x‖ :=
    integral_mono_measure (Measure.restrict_mono hsubset le_rfl)
      (Eventually.of_forall (fun _ => norm_nonneg _)) hwi
  have hiK : 0 ≤ ∫ y, ‖K y‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hI := (hbound a R hR).2.trans (mul_le_mul_of_nonneg_left hmono hiK)
  have hVa : 0 < (volume (PDE.euclideanBall a R)).toReal :=
    PDE.volume_euclideanBall_toReal_pos a hR
  have hV2 : 0 < (volume (PDE.euclideanBall (0 : PDE.Vec d) (2 * R))).toReal :=
    PDE.volume_euclideanBall_toReal_pos 0 h2R
  have hvol : (volume (PDE.euclideanBall (0 : PDE.Vec d) (2 * R))).toReal =
      (2 : ℝ) ^ d * (volume (PDE.euclideanBall a R)).toReal := by
    rw [PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 h2R,
      PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos a hR, mul_pow]
    ring
  have he : (volume (PDE.euclideanBall a R)).toReal⁻¹ *
        ((∫ y, ‖K y‖) * ∫ x in PDE.euclideanBall 0 (2 * R), ‖w x‖) =
      ((∫ y, ‖K y‖) * (2 : ℝ) ^ d) *
        ((volume (PDE.euclideanBall (0 : PDE.Vec d) (2 * R))).toReal⁻¹ *
          ∫ x in PDE.euclideanBall 0 (2 * R), ‖w x‖) := by
    rw [hvol]
    field_simp
  change (volume (PDE.euclideanBall a R)).toReal⁻¹ * _ ≤ _
  exact (mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hVa.le)).trans_eq he

/-- Every actual smooth compact convolution of the distributional solution
vanishes, by genuine harmonic mean values and the actual average limit. -/
theorem compact_convolution_eq_zero_of_distributional {d : ℕ} (hd : 2 ≤ d)
    {w : PDE.Vec d → ℝ} (hw : LocallyIntegrable w)
    (hweak : ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, w x * PDE.euclideanCoordLaplacian φ x) = 0)
    (hlim : Tendsto (fun n : ℕ =>
      PDE.integralAverage (PDE.euclideanBall 0 (2 * ((n : ℝ) + 1)))
        (fun x => ‖w x‖)) atTop (𝓝 0))
    {K : PDE.Vec d → ℝ} (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hcK : HasCompactSupport K) :
    ∀ a, (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) a = 0 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨hsmooth, hharm⟩ :=
    contDiff_harmonic_convolution_of_distributional hw hweak hK hcK
  intro a
  have hmean (n : ℕ) :
      PDE.integralAverage (PDE.euclideanBall a ((n : ℝ) + 1))
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) =
          (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) a :=
    native_smooth_harmonic_mean_value hd (hsmooth.of_le (by norm_num))
      (R := (n : ℝ) + 2) (by positivity) (fun y _ => hharm y)
      (by positivity) (by linarith)
  have hpoint : ∀ᶠ n : ℕ in atTop,
      ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) a‖ ≤
        ((∫ y, ‖K y‖) * (2 : ℝ) ^ d) *
          PDE.integralAverage (PDE.euclideanBall 0 (2 * ((n : ℝ) + 1)))
            (fun x => ‖w x‖) := by
    filter_upwards [eventually_native_average_norm_convolution_le hK.continuous hcK hw a]
      with n hn
    rw [← hmean n]
    exact (norm_native_integralAverage_le _ _).trans hn
  have hzero := (tendsto_const_nhds (x := ((∫ y, ‖K y‖) * (2 : ℝ) ^ d))).mul hlim
  have hn : ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) a‖ ≤ 0 := by
    simpa only [mul_zero] using ge_of_tendsto hzero hpoint
  exact norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))

/-- L1 Liouville uniqueness, recovering the genuine original function almost
everywhere through Mathlib's normalized-bump approximate identity. -/
theorem ae_eq_zero_of_distributional_of_average_norm_tendsto {d : ℕ} (hd : 2 ≤ d)
    {w : PDE.Vec d → ℝ} (hw : LocallyIntegrable w)
    (hweak : ∀ φ : PDE.Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, w x * PDE.euclideanCoordLaplacian φ x) = 0)
    (hlim : Tendsto (fun n : ℕ =>
      PDE.integralAverage (PDE.euclideanBall 0 (2 * ((n : ℝ) + 1)))
        (fun x => ‖w x‖)) atTop (𝓝 0)) :
    w =ᵐ[volume] 0 := by
  let R : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let b : ℕ → ContDiffBump (0 : PDE.Vec d) := fun n =>
    ⟨R n / 2, R n, half_pos (hR n), half_lt_self (hR n)⟩
  have hbl : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    simpa only [b, R, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hratio : ∀ᶠ n : ℕ in atTop, (b n).rOut ≤ 2 * (b n).rIn := by
    exact Eventually.of_forall (fun n => by dsimp [b]; linarith)
  have happrox := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hbl hratio hw
  have hz (n : ℕ) (x : PDE.Vec d) :
      ((b n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x = 0 :=
    compact_convolution_eq_zero_of_distributional hd hw hweak hlim
      (b n).contDiff_normed (b n).hasCompactSupport_normed x
  filter_upwards [happrox] with x hx
  have hx' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (w x)) := by
    simpa only [hz] using hx
  exact tendsto_nhds_unique hx' tendsto_const_nhds

end HarmonicMeasure.Potential


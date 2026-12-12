module

public import PDEFoundation.PDE.HarmonicDerivativeBounds
public import PDEFoundation.PDE.HarmonicLinfty
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section


/-! A concrete nonnegative harmonic comparison from actual local ball
means. Reuses EllipticRegularityLean1e29da02bcc6e3c2359a5b8e0559e76d02ec4002,
Apache2.0, Scott Armstrong, Tuomo Kuusi, Amelie Loher and contributors.
The average comparison adapts that repository's private HarmonicLinfty
integralAverage_sq_mono_ball to arbitrary radii and local nonnegativity. -/
noncomputable section
open Filter MeasureTheory Set
open PDE
open scoped ENNReal Topology
namespace HarmonicMeasure.Annular

theorem ballAverage_le_of_subset {d : ℕ} (f : Vec d → ℝ)
    (x y : Vec d) (R r : ℝ) (hR : 0<R) (hr : 0<r)
    (hsub : euclideanBall y r⊆euclideanBall x R)
    (hi : IntegrableOn f (euclideanBall x R) volume)
    (hpos : ∀ z∈euclideanBall x R,0≤f z) :
    integralAverage (euclideanBall y r) f≤
      (R/r)^d*integralAverage (euclideanBall x R) f := by
  have hInt : (∫ z in euclideanBall y r,f z)≤∫ z in euclideanBall x R,f z := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem (isOpen_euclideanBall x R).measurableSet] with z hz
      exact hpos z hz
    · exact ae_of_all _ fun z hz => hsub hz
  have hSmallPos := volume_euclideanBall_toReal_pos y hr
  have hBigPos := volume_euclideanBall_toReal_pos x hR
  have hRatio : (volume (euclideanBall x R)).toReal/
      (volume (euclideanBall y r)).toReal=(R/r)^d :=
    volume_euclideanBall_toReal_div_eq_div_pow x y hr hR
  have hq : (R/r)^d≠0 := pow_ne_zero _ (div_ne_zero hR.ne' hr.ne')
  have he : (volume (euclideanBall x R)).toReal/(R/r)^d=
      (volume (euclideanBall y r)).toReal := by
    have hm := (div_eq_iff hSmallPos.ne').mp hRatio
    rw [hm]
    field_simp
  have hCoeff : (volume (euclideanBall y r)).toReal⁻¹=
      (R/r)^d*(volume (euclideanBall x R)).toReal⁻¹ := by
    rw [←he]
    field_simp
  unfold integralAverage
  rw [hCoeff]
  have hNormInt := mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hBigPos.le)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNormInt
    (pow_nonneg (div_nonneg hR.le hr.le) d)

theorem local_smooth_integrable_ball {d : ℕ} (f : Vec d → ℝ)
    (x : Vec d) (R r : ℝ) (hr : 0≤r) (hrR : r<R)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (euclideanBall x R)) :
    IntegrableOn f (euclideanBall x r) volume := by
  have hsub : euclideanClosedBall x r⊆euclideanBall x R := by
    intro z hz
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (hr.trans_lt hrR)).mpr
    exact ((mem_euclideanClosedBall_iff_vecEuclideanNorm_le hr).mp hz).trans_lt hrR
  have hc : ContinuousOn f (euclideanClosedBall x r) := hf.continuousOn.mono hsub
  have hi : IntegrableOn f (euclideanClosedBall x r) volume :=
    ContinuousOn.integrableOn_compact (isCompact_euclideanClosedBall x hr) hc
  apply hi.mono_set
  intro z hz
  change euclideanSqDist z x≤r^2
  exact le_of_lt hz

theorem nonnegative_harmonic_harnack {d : ℕ} (hd : 0<d) (H : Vec d → ℝ)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (euclideanBall 0 2))
    (hharm : ∀ z∈euclideanBall (0 : Vec d) 2,euclideanCoordLaplacian H z=0)
    (hpos : ∀ z∈euclideanBall (0 : Vec d) 2,0≤H z)
    (x y : Vec d) (hx : x∈euclideanClosedBall (0 : Vec d) (1/2))
    (hy : y∈euclideanClosedBall (0 : Vec d) (3/2)) :
    H y≤(28 : ℝ)^d*H x := by
  have hxn : vecEuclideanNorm (x-0)≤1/2 :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num)).mp hx
  have hyn : vecEuclideanNorm (y-0)≤3/2 :=
    (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num)).mp hy
  have hyOuter : euclideanBall y (1/2)⊆euclideanBall (0 : Vec d) 2 := by
    apply euclideanBall_subset_of_center_norm_add_le (by norm_num) (by norm_num)
    linarith
  have hySmall : euclideanBall y (1/4)⊆euclideanBall (0 : Vec d) (7/4) := by
    apply euclideanBall_subset_of_center_norm_add_le (by norm_num) (by norm_num)
    linarith
  have hxOuter : euclideanBall x (3/2)⊆euclideanBall (0 : Vec d) 2 := by
    apply euclideanBall_subset_of_center_norm_add_le (by norm_num) (by norm_num)
    linarith
  have hZeroSmall : euclideanBall (0 : Vec d) (1/4)⊆euclideanBall x 1 := by
    apply euclideanBall_subset_of_center_norm_add_le (by norm_num) (by norm_num)
    have he : vecEuclideanNorm (0-x)=vecEuclideanNorm (x-0) := by
      simpa only [zero_sub,sub_zero] using vecEuclideanNorm_neg x
    rw [he]
    linarith
  have hMeanY : integralAverage (euclideanBall y (1/4)) H=H y :=
    integralAverage_euclideanBall_eq_center_of_harmonicOn hd (hH.mono hyOuter)
      (fun z hz => hharm z (hyOuter hz)) (by norm_num) (by norm_num)
  have hMeanZeroBig : integralAverage (euclideanBall (0 : Vec d) (7/4)) H=H 0 :=
    integralAverage_euclideanBall_eq_center_of_harmonicOn hd hH hharm (by norm_num) (by norm_num)
  have hMeanZero : integralAverage (euclideanBall (0 : Vec d) (1/4)) H=H 0 :=
    integralAverage_euclideanBall_eq_center_of_harmonicOn hd hH hharm (by norm_num) (by norm_num)
  have hMeanX : integralAverage (euclideanBall x 1) H=H x :=
    integralAverage_euclideanBall_eq_center_of_harmonicOn hd (hH.mono hxOuter)
      (fun z hz => hharm z (hxOuter hz)) (by norm_num) (by norm_num)
  have hZeroBigSub : euclideanBall (0 : Vec d) (7/4)⊆euclideanBall (0 : Vec d) 2 :=
    euclideanBall_mono (by norm_num) (by norm_num)
  have hxSmallSub : euclideanBall x 1⊆euclideanBall (0 : Vec d) 2 :=
    (euclideanBall_mono (by norm_num) (by norm_num)).trans hxOuter
  have hY := ballAverage_le_of_subset H 0 y (7/4) (1/4) (by norm_num) (by norm_num)
    hySmall (local_smooth_integrable_ball H 0 2 (7/4) (by norm_num) (by norm_num) hH)
    (fun z hz => hpos z (hZeroBigSub hz))
  have hX := ballAverage_le_of_subset H x 0 1 (1/4) (by norm_num) (by norm_num)
    hZeroSmall (local_smooth_integrable_ball H x (3/2) 1 (by norm_num) (by norm_num) (hH.mono hxOuter))
    (fun z hz => hpos z (hxSmallSub hz))
  rw [hMeanY,hMeanZeroBig] at hY
  rw [hMeanZero,hMeanX] at hX
  calc
    H y≤(7 : ℝ)^d*H 0 := by norm_num at hY;exact hY
    _≤(7 : ℝ)^d*((4 : ℝ)^d*H x) := mul_le_mul_of_nonneg_left (by norm_num at hX;exact hX) (by positivity)
    _=(28 : ℝ)^d*H x := by rw [←mul_assoc,←mul_pow];norm_num

theorem normalized_harmonic_uniform_upper {d : ℕ} (hd : 0<d)
    (H : Vec d → ℝ) (hH : ContDiffOn ℝ (⊤ : ℕ∞) H (euclideanBall 0 2))
    (hharm : ∀ z∈euclideanBall (0 : Vec d) 2,euclideanCoordLaplacian H z=0)
    (hpos : ∀ z∈euclideanBall (0 : Vec d) 2,0≤H z)
    (μ : Measure (Vec d)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ x ∂μ,x∈euclideanClosedBall (0 : Vec d) (1/2)) (I : ℝ)
    (hI : ∫ x,H x ∂μ=I) :
    ∀ y∈euclideanClosedBall (0 : Vec d) (3/2),H y≤(28 : ℝ)^d*I := by
  have hsub : euclideanClosedBall (0 : Vec d) (1/2)⊆euclideanBall (0 : Vec d) 2 := by
    intro z hz
    apply (mem_euclideanBall_iff_vecEuclideanNorm_lt (by norm_num : (0 : ℝ)<2)).mpr
    have hn := (mem_euclideanClosedBall_iff_vecEuclideanNorm_le (by norm_num : (0 : ℝ)≤1/2)).mp hz
    linarith
  have hi : Integrable H μ := by
    have hiK : IntegrableOn H (euclideanClosedBall (0 : Vec d) (1/2)) μ :=
      ContinuousOn.integrableOn_compact (isCompact_euclideanClosedBall 0 (by norm_num)) (hH.continuousOn.mono hsub)
    rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hμ] at hiK
  intro y hy
  calc
    H y=∫ _x,H y ∂μ := by simp
    _≤∫ x,(28 : ℝ)^d*H x ∂μ := by
      apply integral_mono_ae (integrable_const _) (hi.const_mul _)
      filter_upwards [hμ] with x hx
      exact nonnegative_harmonic_harnack hd H hH hharm hpos x y hx hy
    _=(28 : ℝ)^d*I := by rw [integral_const_mul,hI]

end HarmonicMeasure.Annular

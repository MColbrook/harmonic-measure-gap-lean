module

public import HarmonicMeanValue
public import Mathlib.Analysis.Convolution

@[expose] public section


/-!
# Actual L1 growth bounds for compact smoothing

Young's L1 inequality here is derived from Mathlib's genuine convolution
integrability and integral-convolution theorem, using the pointwise integral
norm bound. Local truncation then applies that global inequality to an actual
locally integrable function. These are components of the L1 Liouville argument,
not an assumed harmonic representative or an energy identity.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Convolution

namespace HarmonicMeasure.Potential

theorem integral_norm_convolution_le {d : ℕ} {f g : PDE.Vec d → ℝ}
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖) ≤
      (∫ x, ‖f x‖) * ∫ x, ‖g x‖ := by
  have hpoint (x : PDE.Vec d) :
      ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖ ≤
        ((fun y => ‖f y‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖g y‖)) x := by
    simpa only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul] using
      norm_integral_le_integral_norm (fun y => f y * g (x - y))
  calc
    (∫ x, ‖(f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x‖) ≤
        ∫ x, ((fun y => ‖f y‖) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun y => ‖g y‖)) x :=
      integral_mono (hf.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg).norm
        (hf.norm.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg.norm) hpoint
    _ = (∫ x, ‖f x‖) * ∫ x, ‖g x‖ := by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf.norm hg.norm

theorem native_euclideanNorm_sub_le {d : ℕ} (x y : PDE.Vec d) :
    PDE.vecEuclideanNorm (x - y) ≤ PDE.vecEuclideanNorm x + PDE.vecEuclideanNorm y := by
  simp_rw [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  change ‖PDE.Internal.toHilbert (x - y)‖ ≤ ‖PDE.Internal.toHilbert x‖ + ‖PDE.Internal.toHilbert y‖
  rw [map_sub]
  exact norm_sub_le _ _

theorem native_euclideanNorm_le_sub_add {d : ℕ} (x a : PDE.Vec d) :
    PDE.vecEuclideanNorm x ≤ PDE.vecEuclideanNorm (x - a) + PDE.vecEuclideanNorm a := by
  simp_rw [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
  change ‖PDE.Internal.toHilbert x‖ ≤ ‖PDE.Internal.toHilbert (x - a)‖ + ‖PDE.Internal.toHilbert a‖
  rw [map_sub]
  simpa only [sub_add_cancel] using
    norm_add_le (PDE.Internal.toHilbert x - PDE.Internal.toHilbert a) (PDE.Internal.toHilbert a)

/-- Compactness supplies a genuine finite Euclidean support radius. -/
theorem exists_native_compact_support_radius {d : ℕ} {K : PDE.Vec d → ℝ}
    (hcK : HasCompactSupport K) :
    ∃ C : ℝ, 0 < C ∧ tsupport K ⊆ PDE.euclideanBall 0 C := by
  have hcont : Continuous (PDE.vecEuclideanNorm : PDE.Vec d → ℝ) := by
    have he : (PDE.vecEuclideanNorm : PDE.Vec d → ℝ) =
        (fun x => ‖PDE.Internal.toHilbert x‖) := by
      funext x
      exact PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec x
    rw [he]
    exact PDE.Internal.toHilbert.continuous.norm
  obtain ⟨B, hB⟩ := hcK.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  let C : ℝ := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x hx
  apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hC).mpr
  rw [sub_zero]
  have hb : PDE.vecEuclideanNorm x ≤ B := by
    simpa only [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec, norm_norm] using hB x hx
  dsimp [C]
  linarith [le_abs_self B]

/-- Actual local integrability and a quantitative first-moment bound for a
compact convolution. The larger ball contains every sampled source point. -/
theorem integral_norm_compact_convolution_ball_le {d : ℕ} {K w : PDE.Vec d → ℝ}
    (hK : Continuous K) (hcK : HasCompactSupport K) (hw : LocallyIntegrable w)
    {C : ℝ} (hC : 0 < C) (hs : tsupport K ⊆ PDE.euclideanBall 0 C)
    (a : PDE.Vec d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x => ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖)
      (PDE.euclideanBall a R) ∧
    (∫ x in PDE.euclideanBall a R, ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖) ≤
      (∫ y, ‖K y‖) * ∫ x in PDE.euclideanBall 0 (R + PDE.vecEuclideanNorm a + C), ‖w x‖ := by
  let T : ℝ := R + PDE.vecEuclideanNorm a + C
  have ha0 : 0 ≤ PDE.vecEuclideanNorm a := by
    rw [PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec]
    exact norm_nonneg _
  have hT : 0 < T := by dsimp [T]; linarith
  let W : PDE.Vec d → ℝ := (PDE.euclideanBall 0 T).indicator w
  have hmeas : MeasurableSet (PDE.euclideanBall (0 : PDE.Vec d) T) :=
    (PDE.isOpen_euclideanBall 0 T).measurableSet
  have hWon : IntegrableOn w (PDE.euclideanBall 0 T) :=
    (hw.integrableOn_isCompact (PDE.isCompact_euclideanClosedBall 0 hT.le)).mono_set
      (PDE.euclideanBall_subset_euclideanClosedBall 0 T)
  have hW : Integrable W := MeasureTheory.IntegrableOn.integrable_indicator hWon hmeas
  have heq (x : PDE.Vec d) (hx : x ∈ PDE.euclideanBall a R) :
      (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x =
        (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hKy : K y = 0
    · simp only [hKy, zero_mul]
    · have hy := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hC).mp
        (hs (subset_tsupport K (Function.mem_support.mpr hKy)))
      have hxn := (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hx
      rw [sub_zero] at hy
      have hxy : x - y ∈ PDE.euclideanBall 0 T := by
        apply (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hT).mpr
        rw [sub_zero]
        have hnorm := (native_euclideanNorm_sub_le x y).trans
          (add_le_add (native_euclideanNorm_le_sub_add x a) le_rfl)
        dsimp [T]
        linarith
      rw [show W (x - y) = w (x - y) from indicator_of_mem hxy w]
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport hcK
  have hconv : Integrable (K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) :=
    hKi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hW
  have hball : MeasurableSet (PDE.euclideanBall a R) := (PDE.isOpen_euclideanBall a R).measurableSet
  have hnormW : (fun x => ‖W x‖) = (PDE.euclideanBall 0 T).indicator (fun x => ‖w x‖) := by
    funext x
    by_cases hx : x ∈ PDE.euclideanBall 0 T <;> simp [W, hx]
  refine ⟨?_, ?_⟩
  · exact hconv.norm.integrableOn.congr (by
      filter_upwards [ae_restrict_mem hball] with x hx
      exact (congrArg norm (heq x hx)).symm)
  · calc
      (∫ x in PDE.euclideanBall a R, ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖) =
          ∫ x in PDE.euclideanBall a R, ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x‖ :=
        setIntegral_congr_fun hball (fun x hx => congrArg norm (heq x hx))
      _ ≤ ∫ x, ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x‖ :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall (fun _ => norm_nonneg _)) hconv.norm
      _ ≤ (∫ y, ‖K y‖) * ∫ x, ‖W x‖ := integral_norm_convolution_le hKi hW
      _ = (∫ y, ‖K y‖) * ∫ x in PDE.euclideanBall 0 (R + PDE.vecEuclideanNorm a + C), ‖w x‖ := by
        rw [hnormW, integral_indicator hmeas]

theorem exists_integral_norm_compact_convolution_ball_bound {d : ℕ} {K w : PDE.Vec d → ℝ}
    (hK : Continuous K) (hcK : HasCompactSupport K) (hw : LocallyIntegrable w) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : PDE.Vec d) (R : ℝ), 0 < R →
      IntegrableOn (fun x => ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖)
        (PDE.euclideanBall a R) ∧
      (∫ x in PDE.euclideanBall a R, ‖(K ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] w) x‖) ≤
        (∫ y, ‖K y‖) * ∫ x in PDE.euclideanBall 0 (R + PDE.vecEuclideanNorm a + C), ‖w x‖ := by
  obtain ⟨C, hC, hs⟩ := exists_native_compact_support_radius hcK
  exact ⟨C, hC, fun a R hR => integral_norm_compact_convolution_ball_le hK hcK hw hC hs a hR⟩

end HarmonicMeasure.Potential


module

public import PuncturedHarmonicDerivative
public import PDEFoundation.Analysis.HilbertDictionary
public import PDEFoundation.Analysis.HilbertRadialIntegrability

@[expose] public section


/-! Actual L2 facts for bounded punctured-ball harmonic functions. The radial
integrability and coordinate dictionary are reused with their Apache-2 Elliptic
attribution from the selected accepted port. -/

set_option autoImplicit false
namespace HarmonicMeasure.Potential
open PDE PDE.Internal MeasureTheory Set

/-- The inverse Euclidean radius is genuinely square integrable near the origin
in dimension at least three. -/
theorem inverse_radius_memLp_two (d : ℕ) (hd : 3 ≤ d) :
    MemLp (fun x : Vec d => 1 / vecEuclideanNorm x) 2
      (volume.restrict (euclideanBall 0 (1 / 2 : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  have hI : IntegrableOn (fun x : HilbertVec d => ‖x‖ ^ (-2 : ℝ))
      (Metric.ball 0 (1 / 2 : ℝ)) :=
    (integrableOn_norm_rpow_euclideanBall_iff (by norm_num)).mpr (by exact_mod_cast (show -(d : ℤ) < -2 by omega))
  have hMP := measurePreserving_toHilbert (d := d) |>.restrict_preimage
    (measurableSet_ball : MeasurableSet (Metric.ball (0 : HilbertVec d) (1 / 2 : ℝ)))
  have hpre : (toHilbert : Vec d → HilbertVec d) ⁻¹' Metric.ball 0 (1 / 2 : ℝ) =
      euclideanBall 0 (1 / 2 : ℝ) := by
    simpa only [map_zero] using preimage_ball_toHilbert (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [hpre] at hMP
  have hcomp := (hMP.integrable_comp hI.aestronglyMeasurable).mpr hI
  have hInvMeas : AEStronglyMeasurable (fun x : Vec d => 1 / vecEuclideanNorm x)
      (volume.restrict (euclideanBall 0 (1 / 2 : ℝ))) :=
    (measurable_const.div measurable_vecEuclideanNorm).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hInvMeas).mpr
  convert hcomp using 1
  ext x
  simp only [Function.comp_apply, toHilbert_apply, ← Vec.vecEuclideanNorm_eq_norm_toHilbertVec,
    Real.rpow_neg (vecEuclideanNorm_nonneg x), Real.rpow_two, one_div, inv_pow]

/-- Removing the origin leaves the actual restricted volume unchanged. -/
theorem restrict_diff_origin_eq (d : ℕ) (hd : 0 < d) (U : Set (Vec d)) :
    volume.restrict (U \ {0}) = volume.restrict U := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  apply Measure.restrict_congr_set
  have hne : ∀ᵐ x : Vec d ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! (measure_singleton (0 : Vec d))
  filter_upwards [hne] with x hx
  exact propext (by simp only [mem_sdiff, mem_singleton_iff]; tauto)

/-- Actual coordinate L2 membership; the derivative majorant is derived from
boundedness and harmonicity, rather than supplied as an assumption. -/
theorem punctured_harmonic_memLp_two
    (d : ℕ) (hd : 3 ≤ d) (f : Vec d → ℝ) (M : ℝ)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (euclideanBall 0 1 \ {0}))
    (hΔ : ∀ x ∈ euclideanBall 0 1 \ {0}, euclideanCoordLaplacian f x = 0)
    (hM : ∀ x ∈ euclideanBall 0 1 \ {0}, |f x| ≤ M) :
    MemLp f 2 (volume.restrict (euclideanBall 0 (1 / 2 : ℝ))) ∧
      ∀ i : Fin d, MemLp (euclideanCoordDeriv i f) 2
        (volume.restrict (euclideanBall 0 (1 / 2 : ℝ))) := by
  let : NeZero d := ⟨by omega⟩
  let U := euclideanBall (0 : Vec d) (1 / 2 : ℝ)
  have hU : IsOpen U := isOpen_euclideanBall _ _
  have hP : IsOpen (U \ {(0 : Vec d)}) := hU.sdiff isClosed_singleton
  have hsub : U \ {(0 : Vec d)} ⊆ euclideanBall 0 1 \ {0} := by
    intro x hx
    exact ⟨euclideanBall_mono (by norm_num) (by norm_num) hx.1, hx.2⟩
  have hvol := restrict_diff_origin_eq d (by omega) U
  have hmeas : AEStronglyMeasurable f (volume.restrict U) := by
    rw [← hvol]
    exact (hf.mono hsub).continuousOn.aestronglyMeasurable hP.measurableSet
  have hne : ∀ᵐ x ∂volume.restrict U, x ≠ (0 : Vec d) := by
    exact ae_restrict_of_ae (by
      rw [ae_iff]
      simpa only [not_ne_iff] using! (measure_singleton (0 : Vec d)))
  have hmem : ∀ᵐ x ∂volume.restrict U, x ∈ U := ae_restrict_mem hU.measurableSet
  have : IsFiniteMeasure (volume.restrict U) := by
    apply isFiniteMeasure_restrict.mpr
    exact ne_of_lt ((measure_mono (euclideanBall_subset_supBall (by norm_num : (0 : ℝ) < 1 / 2))).trans_lt measure_ball_lt_top)
  refine ⟨MemLp.of_bound hmeas M ?_, ?_⟩
  · filter_upwards [hne, hmem] with x hx0 hx
    exact hM x (hsub ⟨hx, hx0⟩)
  · intro i
    have hcd : ContDiffOn ℝ 1 (euclideanCoordDeriv i f) (U \ {(0 : Vec d)}) := by
      have hh : ContDiffOn ℝ 1 (fderiv ℝ f) (U \ {(0 : Vec d)}) := (hf.mono hsub).fderiv_of_isOpen hP (by simp)
      exact hh.clm_apply contDiffOn_const
    have hgm : AEStronglyMeasurable (euclideanCoordDeriv i f) (volume.restrict U) := by
      rw [← hvol]
      exact hcd.continuousOn.aestronglyMeasurable hP.measurableSet
    let C := 4 * harmonicKernelDerivConst d * M
    apply ((inverse_radius_memLp_two d hd).const_mul C).mono hgm
    filter_upwards [hne, hmem] with x hx0 hx
    have hb := punctured_harmonic_coord_derivative_bound d (by omega) f M hf hΔ hM x hx hx0 i
    rw [Real.norm_eq_abs, norm_mul, Real.norm_eq_abs]
    calc
      |euclideanCoordDeriv i f x| ≤ C / vecEuclideanNorm x := hb
      _ ≤ |C| / vecEuclideanNorm x := div_le_div_of_nonneg_right (le_abs_self C) (vecEuclideanNorm_nonneg x)
      _ = |C| * |1 / vecEuclideanNorm x| := by rw [abs_of_nonneg (one_div_nonneg.mpr (vecEuclideanNorm_nonneg x)), div_eq_mul_inv, one_div]

end HarmonicMeasure.Potential

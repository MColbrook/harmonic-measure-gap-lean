module

public import NewtonianSphere
public import HarmonicMeanValue

@[expose] public section


/-! The ordinary surface-uniform sphere probability. Its measure is the
normalized Mathlib Haar-to-sphere surface measure, pushed forward by the
literal radius dilation. The spherical mean-value proof reuses the
attributed Green and radial-average theorems already ported from
EllipticRegularityLean; it does not define uniformity by equilibrium.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal Laplacian

namespace HarmonicMeasure.Potential

def uniformSphereMeasure (d : ℕ) (_hd : 1 ≤ d) (R : ℝ) : Measure (Euclidean d) :=
  ((PDE.Internal.sphereMeasure d) univ)⁻¹ •
    Measure.map (fun omega : sphere (0 : Euclidean d) 1 => R • (omega : Euclidean d))
      (PDE.Internal.sphereMeasure d)

instance uniformSphereMeasure_probability (d : ℕ) (hd : 1 ≤ d) (R : ℝ) :
    IsProbabilityMeasure (uniformSphereMeasure d hd R) := by
  let _ : NeZero d := ⟨by omega⟩
  refine ⟨?_⟩
  rw [uniformSphereMeasure, Measure.smul_apply, smul_eq_mul, Measure.map_apply
    (by fun_prop : Measurable (fun omega : sphere (0 : Euclidean d) 1 =>
      R • (omega : Euclidean d))) MeasurableSet.univ]
  simp only [preimage_univ]
  exact ENNReal.inv_mul_cancel PDE.Internal.sphereMeasure_univ_ne_zero (measure_ne_top _ _)

def uniformSphereProbability (d : ℕ) (hd : 1 ≤ d) (R : ℝ) :
    ProbabilityMeasure (Euclidean d) := ⟨uniformSphereMeasure d hd R, inferInstance⟩

theorem uniformSphereMeasure_carried (d : ℕ) (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    uniformSphereMeasure d hd R (sphere (0 : Euclidean d) R)ᶜ = 0 := by
  rw [uniformSphereMeasure, Measure.smul_apply, smul_eq_mul, Measure.map_apply
    (by fun_prop : Measurable (fun omega : sphere (0 : Euclidean d) 1 =>
      R • (omega : Euclidean d))) isClosed_sphere.measurableSet.compl]
  have he : (fun omega : sphere (0 : Euclidean d) 1 => R • (omega : Euclidean d)) ⁻¹'
      (sphere (0 : Euclidean d) R)ᶜ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro omega h
    have hn : ‖(omega : Euclidean d)‖ = 1 := mem_sphere_zero_iff_norm.mp omega.2
    exact h (by simp only [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
      hn, mul_one])
  rw [he, measure_empty, mul_zero]

theorem integral_uniformSphere_eq_sphereAverage (d : ℕ) (hd : 1 ≤ d) (R : ℝ)
    (F : Euclidean d → ℝ) (hF : Continuous F) :
    (∫ x, F x ∂uniformSphereMeasure d hd R) = PDE.Internal.sphereAverage 0 R F := by
  rw [uniformSphereMeasure, integral_smul_measure,
    integral_map (by fun_prop : Measurable (fun omega : sphere (0 : Euclidean d) 1 =>
      R • (omega : Euclidean d))).aemeasurable hF.aestronglyMeasurable]
  simp only [PDE.Internal.sphereAverage, zero_add, average_eq, ENNReal.toReal_inv,
    Measure.real_def]

theorem smooth_harmonic_sphere_average (d : ℕ) (hd : 2 ≤ d)
    (u : Euclidean d → ℝ) (hu : ContDiff ℝ 2 u) {S R : ℝ}
    (hR : 0 ≤ R) (hRS : R < S)
    (hharm : ∀ y ∈ ball (0 : Euclidean d) S, Δ u y = 0) :
    PDE.Internal.sphereAverage 0 R u = u 0 := by
  let _ : NeZero d := ⟨by omega⟩
  apply PDE.Internal.sphereAverage_eq_center_of_flux_zero (hu.of_le (by norm_num))
    (0 : Euclidean d) (R := S) ?_ R ⟨hR, hRS⟩
  intro r hr
  have hg := PDE.Internal.weightedSphereFlux_eq_integral_ball_laplacian_of_two_le
    hd hu (0 : Euclidean d) hr.1 hr.2
  have hlap : ∀ y ∈ ball (0 : Euclidean d) r, Δ u y = 0 :=
    fun y hy => hharm y (ball_subset_ball hr.2.le hy)
  rw [setIntegral_congr_fun measurableSet_ball hlap, integral_zero] at hg
  exact (mul_eq_zero.mp hg).resolve_left (pow_ne_zero _ hr.1.ne')


end HarmonicMeasure.Potential

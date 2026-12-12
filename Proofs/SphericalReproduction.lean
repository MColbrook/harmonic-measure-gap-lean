module

public import TranslatedUniformSphere
public import PDEFoundation.Analysis.HilbertPolar

@[expose] public section


/-! Radial reproduction from actual spherical means for bounded measurable
functions. The polar-integral proof is adapted from Scott Armstrong, Tuomo
Kuusi and Amélie Loher, EllipticRegularityLean commit
1e29da02bcc6e3c2359a5b8e0559e76d02ec4002,
PDEFoundation/PDE/HarmonicReproductionRadial.lean (Apache-2.0).
The original continuous-function assumption is replaced by actual measurable
boundedness; its only use was weighted integrability, which is proved here.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem integral_translatedUniformSphere_eq_average_of_stronglyMeasurable
    (d : ℕ) (hd : 1 ≤ d) (c : Euclidean d) (R : ℝ)
    (u : Euclidean d → ℝ) (hu : StronglyMeasurable u) :
    (∫ y, u y ∂translatedUniformSphereMeasure d hd c R) = PDE.Internal.sphereAverage c R u := by
  have ht : Measurable (fun z : Euclidean d => c+z) := by fun_prop
  have hs : Measurable (fun omega : sphere (0 : Euclidean d) 1 => R • (omega : Euclidean d)) := by fun_prop
  have hcomp : StronglyMeasurable (fun z : Euclidean d => u (c+z)) := hu.comp_measurable ht
  rw [translatedUniformSphereMeasure_eq_map, integral_map_of_stronglyMeasurable ht hu,
    uniformSphereMeasure, integral_smul_measure,
    integral_map_of_stronglyMeasurable hs hcomp]
  simp only [PDE.Internal.sphereAverage, average_eq, Measure.real_def,
    ENNReal.toReal_inv, smul_eq_mul]

theorem radial_integral_reproduction_of_bounded_measurable_sphere_means
    (d : ℕ) (hd : 1 ≤ d) (F : ℝ → ℝ) (hF : Continuous F)
    (hc : HasCompactSupport (fun z : Euclidean d => F (‖z‖^2)))
    (u : Euclidean d → ℝ) (hu : Measurable u) (M : ℝ) (hbound : ∀ z, ‖u z‖ ≤ M)
    (havg : ∀ r : ℝ, 0 < r → F (r^2) ≠ 0 → PDE.Internal.sphereAverage 0 r u = u 0) :
    (∫ z, F (‖z‖^2) * u z) = u 0 * ∫ z : Euclidean d, F (‖z‖^2) := by
  let _ : NeZero d := ⟨by omega⟩
  let K : Euclidean d → ℝ := fun z => F (‖z‖^2)
  have hK : Continuous K := hF.comp (continuous_norm.pow 2)
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport hc
  have hGi : Integrable (fun z => K z * u z) :=
    (hKi.norm.mul_const M).mono' (hK.measurable.mul hu).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hbound z) (norm_nonneg (K z)))
  have hpoint (r : ℝ) (hr : 0 < r) :
      (∫ omega : sphere (0 : Euclidean d) 1, K (r • (omega : Euclidean d)) * u (r • (omega : Euclidean d))
        ∂PDE.Internal.sphereMeasure d) =
        u 0 * ∫ omega : sphere (0 : Euclidean d) 1, K (r • (omega : Euclidean d))
          ∂PDE.Internal.sphereMeasure d := by
    have hrad (omega : sphere (0 : Euclidean d) 1) : K (r • (omega : Euclidean d)) = F (r^2) := by
      simp only [K, norm_smul, Real.norm_of_nonneg hr.le,
        mem_sphere_zero_iff_norm.mp omega.2, mul_one]
    simp_rw [hrad]
    by_cases hz : F (r^2) = 0
    · simp only [hz, zero_mul, integral_zero, mul_zero]
    · rw [integral_const_mul]
      have hs := PDE.Internal.integral_sphere_eq_measureReal_smul_sphereAverage u (0 : Euclidean d) r
      simp only [zero_add, smul_eq_mul] at hs
      rw [hs, havg r hr hz]
      simp only [integral_const, smul_eq_mul]
      ring
  have hpolarG := PDE.Internal.integral_eq_integral_Ioi_sphere hGi
  have hpolarK := PDE.Internal.integral_eq_integral_Ioi_sphere hKi
  change (∫ z, K z * u z) = u 0 * ∫ z, K z
  rw [hpolarG, hpolarK, ←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r^(d-1) • (∫ omega, K (r • (omega : Euclidean d)) * u (r • (omega : Euclidean d))
    ∂PDE.Internal.sphereMeasure d) =
    u 0 * (r^(d-1) • ∫ omega, K (r • (omega : Euclidean d)) ∂PDE.Internal.sphereMeasure d)
  rw [hpoint r hr]
  simp only [smul_eq_mul]
  ring


end HarmonicMeasure.Potential

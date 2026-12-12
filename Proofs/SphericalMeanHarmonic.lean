module

public import UniformSphere

@[expose] public section


/-! A genuine converse to the spherical mean-value identity for smooth
functions. The attributed Green and sphere-radius derivative formulas give
zero Laplacian integrals on every small ball; continuity and positive
Lebesgue mass then give the actual pointwise Laplacian, without Taylor or
an assumed harmonicity conclusion.
-/

noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ENNReal Laplacian

namespace HarmonicMeasure.Potential

theorem continuous_nonpos_of_small_ball_integrals_zero (d : ℕ)
    (h : Euclidean d → ℝ) (hc : Continuous h) (x : Euclidean d)
    {R : ℝ} (hR : 0 < R) (hI : ∀ r : ℝ, 0 < r → r < R → ∫ y in ball x r, h y = 0) :
    h x ≤ 0 := by
  by_contra hn
  have hx : 0 < h x := lt_of_not_ge hn
  have hN : {y | h x / 2 < h y} ∈ 𝓝 x :=
    hc.continuousAt.eventually (Ioi_mem_nhds (by linarith : h x / 2 < h x))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hN
  let r : ℝ := min R δ / 2
  have hr : 0 < r := by dsimp [r]; exact div_pos (lt_min hR hδ) (by norm_num)
  have hrR : r < R := by dsimp [r]; linarith [min_le_left R δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right R δ]
  have hvl : volume (ball x r) < ⊤ :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall x r).measure_lt_top
  have hvp : 0 < (volume (ball x r)).toReal := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨x, mem_ball_self hr⟩).ne' hvl.ne
  let _ : Fact (volume (ball x r) < ⊤) := ⟨hvl⟩
  have hic : IntegrableOn (fun _ : Euclidean d => h x / 2) (ball x r) := integrable_const _
  have hih : IntegrableOn h (ball x r) :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hcmp := setIntegral_mono_on hic hih measurableSet_ball (fun y hy =>
    (hball (ball_subset_ball hrδ.le hy)).le)
  rw [hI r hr hrR, setIntegral_const] at hcmp
  change (volume (ball x r)).toReal * (h x / 2) ≤ 0 at hcmp
  nlinarith

theorem continuous_eq_zero_of_small_ball_integrals_zero (d : ℕ)
    (h : Euclidean d → ℝ) (hc : Continuous h) (x : Euclidean d)
    {R : ℝ} (hR : 0 < R) (hI : ∀ r : ℝ, 0 < r → r < R → ∫ y in ball x r, h y = 0) :
    h x = 0 := by
  have hle := continuous_nonpos_of_small_ball_integrals_zero d h hc x hR hI
  have hge := continuous_nonpos_of_small_ball_integrals_zero d (fun y => -h y) hc.neg x hR
    (fun r hr hrR => by rw [integral_neg, hI r hr hrR, neg_zero])
  linarith

theorem laplacian_eq_zero_of_spherical_mean (d : ℕ) (hd : 2 ≤ d)
    (g : Euclidean d → ℝ) (hg : ContDiff ℝ 2 g) (x : Euclidean d)
    {R : ℝ} (hR : 0 < R)
    (hmean : ∀ r : ℝ, 0 < r → r < R → PDE.Internal.sphereAverage x r g = g x) :
    Δ g x = 0 := by
  let _ : NeZero d := ⟨by omega⟩
  have hflux (r : ℝ) (hr : 0 < r) (hrR : r < R) : PDE.Internal.sphereFlux x r g = 0 := by
    have he : (fun t : ℝ => PDE.Internal.sphereAverage x t g) =ᶠ[𝓝 r] fun _ => g x := by
      filter_upwards [Ioo_mem_nhds hr hrR] with t ht
      exact hmean t ht.1 ht.2
    have hdg := PDE.Internal.hasDerivAt_sphereAverage (hg.of_le (by norm_num)) x r
    have hd0 : HasDerivAt (fun t : ℝ => PDE.Internal.sphereAverage x t g) 0 r :=
      (hasDerivAt_const r (g x)).congr_of_eventuallyEq he
    have hz := hdg.unique hd0
    simp only [smul_eq_mul] at hz
    change ((PDE.Internal.sphereMeasure d).real univ)⁻¹ * PDE.Internal.sphereFlux x r g = 0 at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero PDE.Internal.sphereMeasure_real_univ_ne_zero)
  have hlap : Continuous (Δ g) := by
    rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    have hi : Continuous (iteratedFDeriv ℝ 2 g) := hg.continuous_iteratedFDeriv (by norm_num)
    fun_prop
  apply continuous_eq_zero_of_small_ball_integrals_zero d (Δ g) hlap x hR
  intro r hr hrR
  have hgreen := PDE.Internal.weightedSphereFlux_eq_integral_ball_laplacian_of_two_le hd hg x hr hrR
  rw [hflux r hr hrR, mul_zero] at hgreen
  exact hgreen.symm


end HarmonicMeasure.Potential

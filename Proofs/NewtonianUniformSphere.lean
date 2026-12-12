module

public import UniformSphere
public import NewtonianOffSourceHarmonic

@[expose] public section


/-! Shell theorem for the ordinary surface-uniform sphere probability,
followed by its identification with the genuine canonical equilibrium
probability. The surface probability is independently defined from volume,
not from an equilibrium-property record.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal Laplacian

namespace HarmonicMeasure.Potential

theorem uniformSphere_realPotential_outer (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : Euclidean d) (hx : R < ‖x‖) :
    realNewtonianPotential d (uniformSphereMeasure d (by omega) R) x =
      newtonianFundamental d x := by
  let δ : ℝ := (‖x‖ - R) / 8
  let S : ℝ := (‖x‖ + R) / 2
  let u : Euclidean d → ℝ := fun y => cutNewtonianProfile d δ (y-x)
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hRS : R < S := by dsimp [S]; linarith
  have hsep (y : Euclidean d) (hy : ‖y‖ ≤ S) : 2*δ < ‖y-x‖ := by
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel, norm_sub_rev] at ht
    dsimp [δ, S] at *
    linarith
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    (cutNewtonianProfile_contDiff d hδ).comp
      (contDiff_id.sub contDiff_const)
  have hmean : PDE.Internal.sphereAverage 0 R u = u 0 := by
    apply smooth_harmonic_sphere_average d (by omega) u (hu.of_le (by norm_num)) hR.le hRS
    intro y hy
    have hn : ‖y‖ < S := by simpa only [mem_ball, dist_zero_right] using hy
    simpa only [u, sub_eq_add_neg, laplacian_translate, Pi.zero_apply] using
      cutNewtonianProfile_harmonic_outer d hδ (y-x) (hsep y hn.le)
  calc
    _ = ∫ y, u y ∂uniformSphereMeasure d (by omega) R := by
      apply integral_congr_ae
      filter_upwards [show ∀ᵐ y ∂uniformSphereMeasure d (by omega) R,
        y ∈ sphere (0 : Euclidean d) R from ae_iff.mpr (uniformSphereMeasure_carried d (by omega) hR)]
        with y hy
      have hn : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
      rw [show u y = newtonianFundamental d (y-x) from
        cutNewtonianProfile_eq_outer d hδ (y-x) (hsep y (by rw [hn]; exact hRS.le)).le]
      simp only [newtonianFundamental, norm_sub_rev]
    _ = PDE.Internal.sphereAverage 0 R u :=
      integral_uniformSphere_eq_sphereAverage d (by omega) R u hu.continuous
    _ = u 0 := hmean
    _ = _ := by
      rw [show u 0 = newtonianFundamental d (0-x) from
        cutNewtonianProfile_eq_outer d hδ (0-x) (hsep 0 (by simpa [S] using (by linarith : 0 ≤ (‖x‖+R)/2))).le]
      simp only [newtonianFundamental, zero_sub, norm_neg]

theorem uniformSphere_potential_outer (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : Euclidean d) (hx : R < ‖x‖) :
    newtonianPotential d (uniformSphereMeasure d (by omega) R) x = newtonianKernel d x 0 := by
  let δ : ℝ := (‖x‖-R)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hs := uniformSphereMeasure_carried d (by omega) hR
  have hsep : ∀ y ∈ sphere (0 : Euclidean d) R, 2*δ ≤ ‖x-y‖ := by
    intro y hy
    have hn : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hy
    have ht := norm_add_le (x-y) y
    rw [sub_add_cancel, hn] at ht
    dsimp [δ]
    linarith
  have hnot : x ∉ sphere (0 : Euclidean d) R := by
    intro hy
    have hn := mem_sphere_zero_iff_norm.mp hy
    linarith
  have hi := integrable_newtonian_of_separated d hδ
    (uniformSphereMeasure d (by omega) R) (sphere (0 : Euclidean d) R)
    (isCompact_sphere _ _) hs x hsep
  rw [←ofReal_realNewtonianPotential_eq_of_no_atom d hd _ x
    (no_atom_outside_carried_set _ _ hs hnot) hi, uniformSphere_realPotential_outer d hd hR x hx]
  simpa only [sub_zero] using ofReal_fundamental_eq_kernel_of_ne d hd
    (show x ≠ 0 by intro h; simp only [h, norm_zero] at hx; linarith)

theorem uniformSphere_potential_le_on_sphere (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : Euclidean d) (hx : x ∈ sphere (0 : Euclidean d) R) :
    newtonianPotential d (uniformSphereMeasure d (by omega) R) x ≤ newtonianSphereLevel d R := by
  let μ := uniformSphereMeasure d (by omega) R
  let f : ℝ → ℝ≥0∞ := fun r => newtonianPotential d μ (r • x)
  have hn : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
  have hc : Continuous (fun r : ℝ => r • x) := continuous_id.smul continuous_const
  have hsc : LowerSemicontinuous f :=
    (lowerSemicontinuous_newtonianPotential d hd μ).comp hc
  have hle := (hsc.lowerSemicontinuousWithinAt (Ioi (1 : ℝ)) 1).le_liminf
  have he : f =ᶠ[𝓝[>] (1 : ℝ)] fun r => newtonianKernel d (r • x) 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 1 < r := hr
    apply uniformSphere_potential_outer d hd hR
    rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ r), hn]
    nlinarith
  have hkernel : Continuous (fun r : ℝ => newtonianKernel d (r • x) 0) := by
    change Continuous ((fun z : Euclidean d × Euclidean d => newtonianKernel d z.1 z.2) ∘
      (fun r : ℝ => (r • x, (0 : Euclidean d))))
    exact (newtonianKernel_continuous d hd).comp (hc.prodMk continuous_const)
  have hlim : Tendsto f (𝓝[>] (1 : ℝ)) (𝓝 (newtonianKernel d x 0)) := by
    have ht : Tendsto (fun r : ℝ => newtonianKernel d (r • x) 0) (𝓝[>] (1 : ℝ))
        (𝓝 (newtonianKernel d ((1 : ℝ) • x) 0)) :=
      (hkernel.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa only [one_smul] using ht.congr' he.symm
  rw [hlim.liminf_eq] at hle
  change newtonianPotential d μ ((1 : ℝ) • x) ≤ newtonianKernel d x 0 at hle
  simpa only [one_smul, newtonianKernel_eq, sub_zero, hn, newtonianSphereLevel] using hle

theorem uniformSphere_energy_eq (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    newtonianEnergy d (uniformSphereMeasure d (by omega) R) =
      (newtonianCapacityOn d (sphere (0 : Euclidean d) R))⁻¹ := by
  have hs := uniformSphereMeasure_carried d (by omega) hR
  have hupper : newtonianEnergy d (uniformSphereMeasure d (by omega) R) ≤
      newtonianSphereLevel d R := by
    rw [newtonianEnergy_eq_lintegral_potential]
    calc
      _ ≤ ∫⁻ _x, newtonianSphereLevel d R ∂uniformSphereMeasure d (by omega) R := by
        apply lintegral_mono_ae
        filter_upwards [show ∀ᵐ x ∂uniformSphereMeasure d (by omega) R,
          x ∈ sphere (0 : Euclidean d) R from ae_iff.mpr hs] with x hx
        exact uniformSphere_potential_le_on_sphere d hd hR x hx
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  apply le_antisymm
  · simpa only [newtonianCapacityOn_sphere d hd hR, inv_inv] using hupper
  · exact newtonianMinimum_le_energy_of_supported d (sphere (0 : Euclidean d) R)
      isClosed_sphere.measurableSet (uniformSphereProbability d (by omega) R) hs

theorem uniformSphereProbability_eq_canonical (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R) :
    uniformSphereProbability d (by omega) R =
      canonicalEquilibriumProbability d hd (sphere (0 : Euclidean d) R) (isCompact_sphere _ _)
        (newtonianCapacityOn_sphere_ne_zero d hd hR) := by
  obtain ⟨π, _hπ, huniq⟩ := existsUnique_newtonian_equilibrium_probability d hd
    (sphere (0 : Euclidean d) R) (isCompact_sphere _ _)
    (newtonianCapacityOn_sphere_ne_zero d hd hR)
  have hu := huniq (uniformSphereProbability d (by omega) R)
    ⟨uniformSphereMeasure_carried d (by omega) hR, uniformSphere_energy_eq d hd hR⟩
  have hc := huniq (canonicalEquilibriumProbability d hd (sphere (0 : Euclidean d) R)
    (isCompact_sphere _ _) (newtonianCapacityOn_sphere_ne_zero d hd hR))
    ⟨canonicalEquilibriumProbability_carried d hd _ _ _,
      canonicalEquilibriumProbability_energy d hd _ _ _⟩
  exact hu.trans hc.symm

theorem uniformSphere_potential_inside (d : ℕ) (hd : 3 ≤ d) {R : ℝ} (hR : 0 < R)
    (x : Euclidean d) (hx : x ∈ ball (0 : Euclidean d) R) :
    newtonianPotential d (uniformSphereMeasure d (by omega) R) x = newtonianSphereLevel d R := by
  change newtonianPotential d (uniformSphereProbability d (by omega) R : Measure (Euclidean d)) x = _
  rw [uniformSphereProbability_eq_canonical d hd hR]
  exact canonical_sphere_probability_potential_inside d hd hR x hx


end HarmonicMeasure.Potential

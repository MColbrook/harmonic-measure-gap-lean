module

public import BrownianAveragedExit
public import NewtonianUniformSphere
public import NewtonianMinimumWitness

@[expose] public section


/-! The exact finite surrounding-sphere hitting formula for ordinary
surface-uniform starting points. The hitting law is the actual Brownian
exit kernel averaged over the independently defined surface probability.
It is identified by its derived mass and energy, using genuine uniqueness.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem uniformSphereMeasure_zero_of_subset_ball (d : ℕ) (hd : 1 ≤ d)
    {R : ℝ} (hR : 0 < R) (K : Set (Euclidean d)) (hsub : K ⊆ ball (0 : Euclidean d) R) :
    uniformSphereMeasure d hd R K = 0 := by
  apply measure_mono_null (t := (sphere (0 : Euclidean d) R)ᶜ) ?_
    (uniformSphereMeasure_carried d hd hR)
  intro y hy hs
  have hn : ‖y‖ = R := mem_sphere_zero_iff_norm.mp hs
  have hl : ‖y‖ < R := mem_ball_zero_iff.mp (hsub hy)
  linarith

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat

theorem brownianAveragedExitLaw_uniformSphere_mass (d : ℕ) (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) (K : Set (Ambient d)) (hK : IsCompact K)
    (hsub : K ⊆ ball (0 : Ambient d) R) :
    brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
      (uniformSphereMeasure d (by omega) R) univ =
      newtonianSphereLevel d R * newtonianCapacityOn d K := by
  obtain ⟨g, hfinite, _hreg, hs, _hmE, hmass, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  rw [brownianAveragedExitLaw_mass_eq_mixedEnergy d hd K hK _
    (uniformSphereMeasure_zero_of_subset_ball d (by omega) hR K hsub),
    newtonianMixedEnergy_symm]
  change (∫⁻ y, newtonianPotential d (uniformSphereMeasure d (by omega) R) y
    ∂canonicalCapacitaryMeasure d hd K hK) = _
  calc
    _ = ∫⁻ _y, newtonianSphereLevel d R ∂canonicalCapacitaryMeasure d hd K hK := by
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ y ∂canonicalCapacitaryMeasure d hd K hK, y ∈ K from ae_iff.mpr hs]
        with y hy
      exact uniformSphere_potential_inside d hd hR y (hsub hy)
    _ = _ := by rw [lintegral_const, hmass]

theorem brownianAveragedExitLaw_uniformSphere_energy_le (d : ℕ) (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) (K : Set (Ambient d)) (hK : IsCompact K)
    (hsub : K ⊆ ball (0 : Ambient d) R) :
    let ν := brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
      (uniformSphereMeasure d (by omega) R)
    newtonianEnergy d ν ≤ newtonianSphereLevel d R * ν univ := by
  dsimp only
  rw [newtonianEnergy_eq_lintegral_potential]
  have hs := brownianAveragedExitLaw_carried_closed d K hK.isClosed
    (uniformSphereMeasure d (by omega) R)
    (uniformSphereMeasure_zero_of_subset_ball d (by omega) hR K hsub)
  calc
    _ ≤ ∫⁻ _y, newtonianSphereLevel d R
        ∂brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
          (uniformSphereMeasure d (by omega) R) := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
        (uniformSphereMeasure d (by omega) R), y ∈ K from ae_iff.mpr hs] with y hy
      have h := brownianAveragedExitLaw_potential_le d hd Kᶜ hK.isClosed.isOpen_compl
        (uniformSphereMeasure d (by omega) R) y
      rw [uniformSphere_potential_inside d hd hR y (hsub hy)] at h
      exact h
    _ = _ := lintegral_const _

theorem brownianAveragedExitLaw_uniformSphere_eq_scaled_canonical (d : ℕ) (hd : 3 ≤ d)
    {R : ℝ} (hR : 0 < R) (K : Set (Ambient d)) (hK : IsCompact K)
    (hsub : K ⊆ ball (0 : Ambient d) R) :
    brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
      (uniformSphereMeasure d (by omega) R) =
      newtonianSphereLevel d R • canonicalCapacitaryMeasure d hd K hK := by
  let ν := brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl
    (uniformSphereMeasure d (by omega) R)
  have hm := brownianAveragedExitLaw_uniformSphere_mass d hd hR K hK hsub
  by_cases hcap : newtonianCapacityOn d K = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (by simpa only [hcap, mul_zero] using hm)
    obtain ⟨g, _hfinite, _hreg, _hs, _hmE, hmass, _hdata⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
    have he0 : canonicalCapacitaryMeasure d hd K hK = 0 :=
      Measure.measure_univ_eq_zero.mp (hmass.trans hcap)
    change ν = _
    rw [hν0, he0, smul_zero]
  · apply measure_eq_scaled_canonical_of_energy_le d hd K hK hcap ν
      (brownianAveragedExitLaw_carried_closed d K hK.isClosed _
        (uniformSphereMeasure_zero_of_subset_ball d (by omega) hR K hsub))
      (newtonianSphereLevel d R)
      (ENNReal.div_pos (newtonianCoefficient_pos d).ne'
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)).ne'
      (newtonianSphereLevel_ne_top d hd hR) hm
    exact brownianAveragedExitLaw_uniformSphere_energy_le d hd hR K hK hsub


end HarmonicMeasure.Heat

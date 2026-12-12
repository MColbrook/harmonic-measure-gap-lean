module

public import BrownianSphereLaw

@[expose] public section


/-! A finite starting measure whose actual Newtonian potential is constant
on the compact target has an exactly identified averaged Brownian hitting
law. The constant-potential premise is a natural source condition; the
ordinary translated sphere consumer proves it explicitly.
-/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem brownianAveragedExitLaw_mass_of_constant_potential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) (σ : Measure (Ambient d)) [IsFiniteMeasure σ]
    (hσ : σ K = 0) (C : ℝ≥0∞) (hU : ∀ y ∈ K, newtonianPotential d σ y = C) :
    brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ univ =
      C * newtonianCapacityOn d K := by
  obtain ⟨g, hfinite, _hreg, hs, _hmE, hmass, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  rw [brownianAveragedExitLaw_mass_eq_mixedEnergy d hd K hK σ hσ, newtonianMixedEnergy_symm]
  change (∫⁻ y, newtonianPotential d σ y ∂canonicalCapacitaryMeasure d hd K hK) = _
  calc
    _ = ∫⁻ _y, C ∂canonicalCapacitaryMeasure d hd K hK := by
      apply lintegral_congr_ae
      filter_upwards [show ∀ᵐ y ∂canonicalCapacitaryMeasure d hd K hK, y ∈ K from ae_iff.mpr hs]
        with y hy
      exact hU y hy
    _ = _ := by rw [lintegral_const, hmass]

theorem brownianAveragedExitLaw_energy_of_constant_potential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) (σ : Measure (Ambient d)) [IsFiniteMeasure σ]
    (hσ : σ K = 0) (C : ℝ≥0∞) (hU : ∀ y ∈ K, newtonianPotential d σ y = C) :
    let ν := brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ
    newtonianEnergy d ν ≤ C * ν univ := by
  dsimp only
  rw [newtonianEnergy_eq_lintegral_potential]
  have hs := brownianAveragedExitLaw_carried_closed d K hK.isClosed σ hσ
  calc
    _ ≤ ∫⁻ _y, C ∂brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ,
        y ∈ K from ae_iff.mpr hs] with y hy
      have h := brownianAveragedExitLaw_potential_le d hd Kᶜ hK.isClosed.isOpen_compl σ y
      rw [hU y hy] at h
      exact h
    _ = _ := lintegral_const _

theorem brownianAveragedExitLaw_eq_of_constant_potential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) (σ : Measure (Ambient d)) [IsFiniteMeasure σ]
    (hσ : σ K = 0) (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hU : ∀ y ∈ K, newtonianPotential d σ y = C) :
    brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ =
      C • canonicalCapacitaryMeasure d hd K hK := by
  let ν := brownianAveragedExitLaw d Kᶜ hK.isClosed.isOpen_compl σ
  have hm := brownianAveragedExitLaw_mass_of_constant_potential d hd K hK σ hσ C hU
  by_cases hcap : newtonianCapacityOn d K = 0
  · have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp (by simpa only [hcap, mul_zero] using hm)
    obtain ⟨g, _hfinite, _hreg, _hs, _hmE, hmass, _hdata⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
    have he0 : canonicalCapacitaryMeasure d hd K hK = 0 :=
      Measure.measure_univ_eq_zero.mp (hmass.trans hcap)
    change ν = _
    rw [hν0, he0, smul_zero]
  · exact measure_eq_scaled_canonical_of_energy_le d hd K hK hcap ν
      (brownianAveragedExitLaw_carried_closed d K hK.isClosed σ hσ) C hC0 hCtop hm
      (brownianAveragedExitLaw_energy_of_constant_potential d hd K hK σ hσ C hU)


end HarmonicMeasure.Heat

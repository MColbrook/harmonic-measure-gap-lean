module

public import BrownianHitEnergy

@[expose] public section


/-! A first actual comparison between Brownian hitting mass and the literal
canonical capacitary potential. Genuine finite hitting-law energy discharges
the polar-exception condition. In particular compact sets of zero Newtonian
energy-capacity are avoided. The reverse mass comparison remains separate. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal

namespace HarmonicMeasure.Heat

theorem mixedEnergy_brownianExitLaw_le_potential (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (x : Ambient d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] :
    newtonianMixedEnergy d (brownianExitLaw d U hU x) μ ≤ newtonianPotential d μ x := by
  rw [newtonianMixedEnergy_symm]
  unfold newtonianMixedEnergy newtonianPotential
  apply lintegral_mono
  intro y
  exact (newtonianPotential_brownianExitLaw_le_kernel d hd U hU x y).trans_eq
    (newtonianKernel_symm d y x)

theorem brownianExitLaw_mass_le_canonical_potential (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) {x : Ambient d} (hx : x ∉ K) :
    brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x univ ≤
      newtonianPotential d (canonicalCapacitaryMeasure d hd K hK) x := by
  obtain ⟨g, hfinite, _hdata⟩ := canonicalCapacitaryMeasure_source_data d hd K hK
  let _ : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  have hM : newtonianMixedEnergy d (brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x)
      (canonicalCapacitaryMeasure d hd K hK) =
      brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x univ := by
    unfold newtonianMixedEnergy
    rw [lintegral_congr_ae (brownianExitLaw_ae_canonical_contact d hd K hK hx)]
    simp only [lintegral_const, one_mul]
  rw [←hM]
  exact mixedEnergy_brownianExitLaw_le_potential d hd Kᶜ hK.isClosed.isOpen_compl x _

theorem brownianExitLaw_eq_zero_of_capacity_eq_zero (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsCompact K) {x : Ambient d} (hx : x ∉ K)
    (hcap : newtonianCapacityOn d K = 0) :
    brownianExitLaw d Kᶜ hK.isClosed.isOpen_compl x = 0 := by
  obtain ⟨g, _hfinite, _hregular, _hs, _hmassEnergy, hmass, _hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  have hmu : canonicalCapacitaryMeasure d hd K hK = 0 :=
    Measure.measure_univ_eq_zero.mp (hmass.trans hcap)
  have hbound := brownianExitLaw_mass_le_canonical_potential d hd K hK hx
  rw [hmu] at hbound
  simp only [newtonianPotential, lintegral_zero_measure] at hbound
  exact Measure.measure_univ_eq_zero.mp (le_antisymm hbound bot_le)


end HarmonicMeasure.Heat

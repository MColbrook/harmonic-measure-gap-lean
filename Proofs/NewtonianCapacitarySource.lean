module

public import NewtonianFrostman

@[expose] public section


/-! A genuinely constructed normalized Newtonian capacitary source, with
both source-a.e. contact and zero-capacity exceptional-set contact retained.
Its actual weak PDE and genuine L2 gradient are included for heat-flow use.
The capacity-zero assertion uses the literal probability-energy capacity;
no Brownian identification or boundary regularity statement is implied. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem finiteEnergy_carried_measure_ae_contact_of_polar_contact
    (d : ℕ) (K : Set (Euclidean d)) (hK : MeasurableSet K)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hνK : ν Kᶜ = 0) (hIν : newtonianEnergy d ν ≠ ⊤)
    (hpolar : newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x ≠ 1} = 0) :
    ∀ᵐ x ∂ν, newtonianPotential d μ x = 1 := by
  let B : Set (Euclidean d) := {x | x ∈ K ∧ newtonianPotential d μ x ≠ 1}
  have hB : MeasurableSet B := hK.inter (measurableSet_eq_fun
    (HarmonicMeasure.Heat.newtonianPotential_measurable d μ) measurable_const).compl
  have hνB : ν B = 0 := finiteNewtonianEnergy_measure_polar_zero d ν hIν B hB hpolar
  have haeK : ∀ᵐ x ∂ν, x ∈ K := ae_iff.mpr hνK
  have haeB : ∀ᵐ x ∂ν, x ∉ B := by
    apply ae_iff.mpr
    simpa only [not_not, ofPred_mem_eq] using hνB
  filter_upwards [haeK, haeB] with x hx hxB
  by_contra hn
  exact hxB ⟨hx, hn⟩

theorem exists_newtonian_capacitary_source
    (d : ℕ) (hd : 3 ≤ d) {K : Set (Euclidean d)} (hK : IsCompact K) :
    ∃ (g : Euclidean d → Euclidean d) (μ : Measure (Euclidean d)),
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖g x‖ ^ (2 : ℝ)) ∧
      μ univ = newtonianCapacityOn d K ∧
      μ univ = BMCompactCapacityV2.variationalCapacity 2 K ∧
      (∀ x, newtonianPotential d μ x ≤ 1) ∧
      newtonianEnergy d μ = μ univ ∧
      (∀ᵐ x ∂μ, newtonianPotential d μ x = 1) ∧
      newtonianCapacityOn d {x | x ∈ K ∧ newtonianPotential d μ x ≠ 1} = 0 ∧
      newtonianEnergy d μ ≠ ⊤ ∧
      MemLp (fun x => (newtonianPotential d μ x).toReal)
        (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      MemLp g 2 volume ∧ Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) volume ∧
      (∀ D : Set (Euclidean d), Bornology.IsBounded D →
        SobolevPair 2 D (fun x => (newtonianPotential d μ x).toReal) g) ∧
      HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g ∧
      (∀ φ : Euclidean d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) ∧
      ∃ φ : ℕ → Euclidean d → ℝ, (∀ j, SmoothTest univ (φ j)) ∧
        Tendsto (fun j => eLpNorm (φ j - fun x => (newtonianPotential d μ x).toReal)
          (ENNReal.ofReal (dirichletSobolevExponent d)) volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => gradient (φ j) x - g x) 2 volume)
          atTop (𝓝 0) := by
  obtain ⟨g, μ, hfinite, hregular, hs, hmassEnergy, hmassVar, hU,
    hI, hcontact, hIfin, hUlp, hg, hgi, hloc, hw, hsource, happrox⟩ :=
      exists_dirichlet_equilibrium_source_energy_identity d hd hK
  let _ := hfinite
  have hmass : μ univ = newtonianCapacityOn d K := hmassVar.trans
    (newtonianCapacityOn_eq_variationalCapacity_of_isCompact d hd K hK).symm
  have hpolar := capacitary_source_contact_polar d hd K hK.measurableSet μ hs hI hmass hU
  exact ⟨g, μ, hfinite, hregular, hs, hmassEnergy, hmass, hmassVar, hU,
    hI, hcontact, hpolar, hIfin, hUlp, hg, hgi, hloc, hw, hsource, happrox⟩


end HarmonicMeasure.Potential

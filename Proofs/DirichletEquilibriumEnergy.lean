module

public import NewtonianDirichletEnergy

@[expose] public section


/-! The genuine variational source has actual Newtonian energy equal to
its actual mass, and its actual potential equals one source-a.e.
All preceding minimum-source properties are retained. The source-a.e.
contact statement does not replace the still separate quasi-everywhere
lower obstacle statement on the whole compact set. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem ae_newtonianPotential_eq_one_of_energy_eq_mass (d : ℕ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    (henergy : newtonianEnergy d μ = μ univ) :
    ∀ᵐ x ∂μ, newtonianPotential d μ x = 1 := by
  apply ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hU)
  · rw [←newtonianEnergy_eq_lintegral_potential, henergy]
    exact measure_ne_top μ univ
  · exact aemeasurable_const
  · rw [←newtonianEnergy_eq_lintegral_potential, henergy]
    simp

theorem exists_dirichlet_equilibrium_source_energy_identity
    (d : ℕ) (hd : 3 ≤ d) {K : Set (FluxSpace d)} (hK : IsCompact K) :
    ∃ (g : FluxSpace d → FluxSpace d) (μ : Measure (FluxSpace d)),
      IsFiniteMeasure μ ∧ μ.Regular ∧ μ Kᶜ = 0 ∧
      μ univ = ENNReal.ofReal (∫ x, ‖g x‖ ^ (2 : ℝ)) ∧
      μ univ = BMCompactCapacityV2.variationalCapacity 2 K ∧
      (∀ x, newtonianPotential d μ x ≤ 1) ∧
      newtonianEnergy d μ = μ univ ∧
      (∀ᵐ x ∂μ, newtonianPotential d μ x = 1) ∧
      newtonianEnergy d μ ≠ ⊤ ∧
      MemLp (fun x => (newtonianPotential d μ x).toReal)
        (ENNReal.ofReal (dirichletSobolevExponent d)) volume ∧
      MemLp g 2 volume ∧ Integrable (fun x => ‖g x‖ ^ (2 : ℝ)) volume ∧
      (∀ D : Set (FluxSpace d), Bornology.IsBounded D →
        SobolevPair 2 D (fun x => (newtonianPotential d μ x).toReal) g) ∧
      HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g ∧
      (∀ φ : FluxSpace d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x)) ∧
      ∃ φ : ℕ → FluxSpace d → ℝ, (∀ j, SmoothTest univ (φ j)) ∧
        Tendsto (fun j => eLpNorm (φ j - fun x => (newtonianPotential d μ x).toReal)
          (ENNReal.ofReal (dirichletSobolevExponent d)) volume) atTop (𝓝 0) ∧
        Tendsto (fun j => eLpNorm (fun x => gradient (φ j) x - g x) 2 volume)
          atTop (𝓝 0) := by
  obtain ⟨g, μ, hfinite, hregular, hsupport, hmassEnergy, hmassCap, hU,
    _hIle, hIfinite, hUlp, hg, hgi, hloc, hw, hsource, happrox⟩ :=
      exists_bounded_dirichlet_equilibrium_source d hd hK
  let _ : IsFiniteMeasure μ := hfinite
  have henergy : newtonianEnergy d μ = μ univ := by
    rw [newtonianEnergy_eq_dirichletEnergy d hd μ K hK hsupport hU hg hw hsource]
    simpa only [Real.rpow_two] using hmassEnergy.symm
  exact ⟨g, μ, hfinite, hregular, hsupport, hmassEnergy, hmassCap, hU, henergy,
    ae_newtonianPotential_eq_one_of_energy_eq_mass d μ hU henergy, hIfinite,
    hUlp, hg, hgi, hloc, hw, hsource, happrox⟩


end HarmonicMeasure.Potential

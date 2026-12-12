module

public import NewtonianUniqueness

@[expose] public section


/-! A literal canonical capacitary measure with proved analytic source data.
The choice is made from the already proved actual source existence theorem.
Uniqueness proves it equals capacity times every actual minimizing probability,
so the choice is not an extra equilibrium-property assumption. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

def canonicalCapacitaryMeasure (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) : Measure (Euclidean d) :=
  Classical.choose (Classical.choose_spec (exists_newtonian_capacitary_source d hd hK))

theorem canonicalCapacitaryMeasure_source_data
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K) :
    ∃ g : Euclidean d → Euclidean d,
      let μ := canonicalCapacitaryMeasure d hd K hK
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
  refine ⟨Classical.choose (exists_newtonian_capacitary_source d hd hK), ?_⟩
  exact Classical.choose_spec (Classical.choose_spec (exists_newtonian_capacitary_source d hd hK))

theorem canonicalCapacitaryMeasure_eq_smul_minimizing_probability
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K ≠ 0)
    (π : ProbabilityMeasure (Euclidean d))
    (hπs : (π : Measure (Euclidean d)) Kᶜ = 0)
    (hπI : newtonianEnergy d (π : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹) :
    canonicalCapacitaryMeasure d hd K hK = newtonianCapacityOn d K • (π : Measure (Euclidean d)) := by
  obtain ⟨g, hfinite, hregular, hs, _hmassEnergy, hmass, _hmassVar, _hU,
    hI, _hcontact, _hpolar, _hIfin, _hUlp, _hg, _hgi, _hloc, _hw, _hsource, _happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  let μ := canonicalCapacitaryMeasure d hd K hK
  let _ : IsFiniteMeasure μ := hfinite
  have hCfin : newtonianCapacityOn d K ≠ ⊤ := by
    rw [←hmass]
    exact measure_ne_top μ univ
  let ν : Measure (Euclidean d) := newtonianCapacityOn d K • (π : Measure (Euclidean d))
  let _ : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact lt_top_iff_ne_top.mpr hCfin⟩
  have hνs : ν Kᶜ = 0 := by
    simp only [ν, Measure.smul_apply, hπs, smul_eq_mul, mul_zero]
  have hνmass : ν univ = newtonianCapacityOn d K := by
    simp only [ν, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hνI : newtonianEnergy d ν = ν univ := by
    rw [hνmass]
    change newtonianEnergy d (newtonianCapacityOn d K • (π : Measure (Euclidean d))) = _
    rw [newtonianEnergy_smul, hπI, pow_two, mul_assoc,
      ENNReal.mul_inv_cancel hcap hCfin, mul_one]
  exact newtonian_capacitary_source_unique d hd K hK.measurableSet μ ν
    hs hνs hI hνI hmass hνmass


end HarmonicMeasure.Potential

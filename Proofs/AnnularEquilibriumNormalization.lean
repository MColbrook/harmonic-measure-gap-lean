module

public import NewtonianCanonical
public import NewtonianDilationPotential

@[expose] public section


/-! Actual equilibrium normalization against every finite-energy carried
probability. The quasi-everywhere contact and upper potential bound are
obtained from the constructed canonical capacitary source, identified with
capacity times the literal minimizing probability. The resulting mixed
Bochner integral includes its actual integrability proof. -/
noncomputable section
open Filter Set MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10

theorem minimizing_probability_eq_normalized_canonical
    (d : ℕ) (hd : 3≤d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) (π : ProbabilityMeasure (Euclidean d))
    (hπK : (π : Measure (Euclidean d)) Kᶜ=0)
    (hπE : newtonianEnergy d (π : Measure (Euclidean d))=(newtonianCapacityOn d K)⁻¹) :
    (π : Measure (Euclidean d))=(newtonianCapacityOn d K)⁻¹ • canonicalCapacitaryMeasure d hd K hK := by
  have hCfin := newtonianCapacityOn_ne_top d K hK (nonempty_of_newtonianCapacityOn_ne_zero d K hcap)
  rw [canonicalCapacitaryMeasure_eq_smul_minimizing_probability d hd K hK hcap π hπK hπE,
    smul_smul,ENNReal.inv_mul_cancel hcap hCfin,one_smul]

theorem minimizing_probability_contact_against_finiteEnergy
    (d : ℕ) (hd : 3≤d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) (π : ProbabilityMeasure (Euclidean d))
    (hπK : (π : Measure (Euclidean d)) Kᶜ=0)
    (hπE : newtonianEnergy d (π : Measure (Euclidean d))=(newtonianCapacityOn d K)⁻¹)
    (σ : Measure (Euclidean d)) [IsFiniteMeasure σ]
    (hσK : σ Kᶜ=0) (hσE : newtonianEnergy d σ≠(⊤ : ℝ≥0∞)) :
    ∀ᵐ x ∂σ,newtonianPotential d (π : Measure (Euclidean d)) x=(newtonianCapacityOn d K)⁻¹ := by
  obtain ⟨g,hfinite,_hregular,_hs,_hmassEnergy,_hmass,_hmassVar,_hU,_hE,_hcontact,hpolar,_⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := hfinite
  have hc := finiteEnergy_carried_measure_ae_contact_of_polar_contact d K hK.measurableSet
    (canonicalCapacitaryMeasure d hd K hK) σ hσK hσE hpolar
  have hn := minimizing_probability_eq_normalized_canonical d hd K hK hcap π hπK hπE
  filter_upwards [hc] with x hx
  rw [hn,newtonianPotential_smul,hx,mul_one]

theorem minimizing_probability_potential_upper
    (d : ℕ) (hd : 3≤d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) (π : ProbabilityMeasure (Euclidean d))
    (hπK : (π : Measure (Euclidean d)) Kᶜ=0)
    (hπE : newtonianEnergy d (π : Measure (Euclidean d))=(newtonianCapacityOn d K)⁻¹) :
    ∀ x,newtonianPotential d (π : Measure (Euclidean d)) x≤(newtonianCapacityOn d K)⁻¹ := by
  obtain ⟨g,_hfinite,_hregular,_hs,_hmassEnergy,_hmass,_hmassVar,hU,_⟩ :=
    canonicalCapacitaryMeasure_source_data d hd K hK
  have hn := minimizing_probability_eq_normalized_canonical d hd K hK hcap π hπK hπE
  intro x
  rw [hn,newtonianPotential_smul]
  simpa only [mul_one] using mul_le_mul' (le_refl ((newtonianCapacityOn d K)⁻¹)) (hU x)

theorem minimizing_probability_mixed_integral
    (d : ℕ) (hd : 3≤d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) (π σ : ProbabilityMeasure (Euclidean d))
    (hπK : (π : Measure (Euclidean d)) Kᶜ=0)
    (hπE : newtonianEnergy d (π : Measure (Euclidean d))=(newtonianCapacityOn d K)⁻¹)
    (hσK : (σ : Measure (Euclidean d)) Kᶜ=0)
    (hσE : newtonianEnergy d (σ : Measure (Euclidean d))≠(⊤ : ℝ≥0∞)) :
    Integrable (fun x => (newtonianPotential d (σ : Measure (Euclidean d)) x).toReal) (π : Measure (Euclidean d)) ∧
      (∫ x,(newtonianPotential d (σ : Measure (Euclidean d)) x).toReal ∂(π : Measure (Euclidean d)))=
        ((newtonianCapacityOn d K)⁻¹).toReal := by
  have hc := minimizing_probability_contact_against_finiteEnergy d hd K hK hcap π hπK hπE
    (σ : Measure (Euclidean d)) hσK hσE
  have hm : newtonianMixedEnergy d (σ : Measure (Euclidean d)) (π : Measure (Euclidean d))=
      (newtonianCapacityOn d K)⁻¹ := by
    change (∫⁻ x,newtonianPotential d (π : Measure (Euclidean d)) x ∂(σ : Measure (Euclidean d)))=_
    rw [lintegral_congr_ae hc]
    simp
  have hs : newtonianMixedEnergy d (π : Measure (Euclidean d)) (σ : Measure (Euclidean d))=
      (newtonianCapacityOn d K)⁻¹ :=
    (newtonianMixedEnergy_symm d (π : Measure (Euclidean d)) (σ : Measure (Euclidean d))).trans hm
  have hi : (∫⁻ x,newtonianPotential d (σ : Measure (Euclidean d)) x ∂(π : Measure (Euclidean d)))≠⊤ := by
    change newtonianMixedEnergy d (π : Measure (Euclidean d)) (σ : Measure (Euclidean d))≠⊤
    rw [hs]
    exact ENNReal.inv_ne_top.mpr hcap
  have hmeas := Heat.newtonianPotential_measurable d (σ : Measure (Euclidean d))
  refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hi,?_⟩
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hi)]
  exact congrArg ENNReal.toReal hs

end HarmonicMeasure.Potential

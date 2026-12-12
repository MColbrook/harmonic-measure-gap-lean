module

public import HarmonicMeasure.MovingCarrierMinimum
public import HarmonicMeasure.EnergyConvergence
public import CompactNewtonianMinimizers

@[expose] public section


/-!
Weak convergence of Newtonian energy minimisers with moving supports. Probabilities on a common compact ambient set concentrate in shrinking neighbourhoods of the limit set. Lower semicontinuity of energy and uniqueness identify the limit.
-/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem movingLift_carried {X : Type*} [MeasurableSpace X]
    (B : Set X) (hB : MeasurableSet B) (π : ProbabilityMeasure X)
    (hsB : (π : Measure X) Bᶜ=0) (A : Set X) (hA : MeasurableSet A)
    (hsA : (π : Measure X) Aᶜ=0) :
    (carriedProbabilityLift B hB π hsB : Measure B) (Subtype.val ⁻¹' A)ᶜ=0 := by
  have hm : ((carriedProbabilityLift B hB π hsB).map (Subtype.val : B → X) : Measure X) Aᶜ=0 := by
    rw [carriedProbabilityLift_map]
    exact hsA
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe hA.compl] at hm
  simpa only [preimage_compl] using hm

set_option backward.isDefEq.respectTransparency false in
 theorem tendsto_canonicalEquilibriumProbability_of_moving_carriers_and_energy
    (d : ℕ) (hd : 3 ≤ d) (B E : Set (Euclidean d)) (hB : IsCompact B)
    (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0) (hEB : E⊆B)
    (π : ℕ → ProbabilityMeasure (Euclidean d))
    (hπB : ∀ n,(π n : Measure (Euclidean d)) Bᶜ=0)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hcarried : ∀ᶠ n in atTop,(π n : Measure (Euclidean d)) (Metric.cthickening (k n) E)ᶜ=0)
    (henergy : limsup (fun n => newtonianEnergy d (π n : Measure (Euclidean d))) atTop ≤
      (newtonianCapacityOn d E)⁻¹) :
    Tendsto π atTop (𝓝 (canonicalEquilibriumProbability d hd E hE hcap)) ∧
      Tendsto (fun n => newtonianEnergy d (π n : Measure (Euclidean d))) atTop
        (𝓝 ((newtonianCapacityOn d E)⁻¹)) := by
  letI : CompactSpace B := isCompact_iff_compactSpace.mp hB
  let π₀ := canonicalEquilibriumProbability d hd E hE hcap
  have hs₀E : (π₀ : Measure (Euclidean d)) Eᶜ=0 := canonicalEquilibriumProbability_carried d hd E hE hcap
  have hs₀B : (π₀ : Measure (Euclidean d)) Bᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr hEB) hs₀E
  let σ₀ := carriedProbabilityLift B hB.measurableSet π₀ hs₀B
  let σ := fun n => carriedProbabilityLift B hB.measurableSet (π n) (hπB n)
  let F : ProbabilityMeasure B → ENNReal := fun η =>
    newtonianEnergy d (η.map (Subtype.val : B → Euclidean d) : Measure (Euclidean d))
  have hF : LowerSemicontinuous F := lowerSemicontinuous_ambient_newtonianEnergy d hd B hB
  have hF₀ : F σ₀=(newtonianCapacityOn d E)⁻¹ := by
    change newtonianEnergy d ((carriedProbabilityLift B hB.measurableSet π₀ hs₀B).map
      (Subtype.val : B → Euclidean d) : Measure (Euclidean d))=_
    rw [carriedProbabilityLift_map]
    exact canonicalEquilibriumProbability_energy d hd E hE hcap
  have hFσ (n : ℕ) : F (σ n)=newtonianEnergy d (π n : Measure (Euclidean d)) := by
    change newtonianEnergy d ((carriedProbabilityLift B hB.measurableSet (π n) (hπB n)).map
      (Subtype.val : B → Euclidean d) : Measure (Euclidean d))=_
    rw [carriedProbabilityLift_map]
  have hσ₀ : (σ₀ : Measure B) (Subtype.val ⁻¹' E)ᶜ=0 :=
    movingLift_carried B hB.measurableSet π₀ hs₀B E hE.measurableSet hs₀E
  have huniq (η : ProbabilityMeasure B) (hηs : (η : Measure B) (Subtype.val ⁻¹' E)ᶜ=0)
      (hη : F η ≤ F σ₀) : η=σ₀ := by
    let ρ := η.map (Subtype.val : B → Euclidean d)
    have hρs : (ρ : Measure (Euclidean d)) Eᶜ=0 := by
      change Measure.map (Subtype.val : B → Euclidean d) (η : Measure B) Eᶜ=0
      rw [Measure.map_apply measurable_subtype_coe hE.measurableSet.compl]
      simpa only [preimage_compl] using hηs
    have hρE : newtonianEnergy d (ρ : Measure (Euclidean d))=(newtonianCapacityOn d E)⁻¹ :=
      le_antisymm (hη.trans_eq hF₀) (newtonianMinimum_le_energy_of_supported d E hE.measurableSet ρ hρs)
    have hExist := existsUnique_newtonian_equilibrium_probability d hd E hE hcap
    have hρ : ρ=π₀ := hExist.unique ⟨hρs,hρE⟩ ⟨hs₀E,canonicalEquilibriumProbability_energy d hd E hE hcap⟩
    apply Subtype.ext
    apply (MeasurableEmbedding.subtype_coe hB.measurableSet).map_injective
    have hm : η.map (Subtype.val : B → Euclidean d)=σ₀.map (Subtype.val : B → Euclidean d) :=
      hρ.trans (carriedProbabilityLift_map B hB.measurableSet π₀ hs₀B).symm
    exact congrArg (fun η : ProbabilityMeasure (Euclidean d) => (η : Measure (Euclidean d))) hm
  have hσcarried : ∀ᶠ n in atTop,(σ n : Measure B) (Subtype.val ⁻¹' Metric.cthickening (k n) E)ᶜ=0 := by
    filter_upwards [hcarried] with n hn
    exact movingLift_carried B hB.measurableSet (π n) (hπB n) _ Metric.isClosed_cthickening.measurableSet hn
  have hσenergy : limsup (fun n => F (σ n)) atTop ≤ F σ₀ := by
    simpa only [hFσ,hF₀] using henergy
  have hlim := tendsto_probability_of_moving_carrier_energy_limsup
    (Subtype.val : B → Euclidean d) continuous_subtype_val E hE.isClosed
    F hF σ₀ hσ₀ huniq σ k hk hσcarried hσenergy
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous σ σ₀ hlim
    (continuous_subtype_val : Continuous (Subtype.val : B → Euclidean d))
  have hener := energy_tendsto_of_lowerSemicontinuous_of_limsup F hF σ σ₀ hlim hσenergy
  constructor
  · simpa only [σ,σ₀,carriedProbabilityLift_map,π₀] using hm
  · simpa only [hFσ,hF₀] using hener

 theorem tendsto_canonicalEquilibriumProbability_of_moving_carriers
    (d : ℕ) (hd : 3 ≤ d) (B E : Set (Euclidean d)) (hB : IsCompact B)
    (hE : IsCompact E) (hcap : newtonianCapacityOn d E≠0) (hEB : E⊆B)
    (π : ℕ → ProbabilityMeasure (Euclidean d))
    (hπB : ∀ n,(π n : Measure (Euclidean d)) Bᶜ=0)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hcarried : ∀ᶠ n in atTop,(π n : Measure (Euclidean d)) (Metric.cthickening (k n) E)ᶜ=0)
    (henergy : limsup (fun n => newtonianEnergy d (π n : Measure (Euclidean d))) atTop ≤
      (newtonianCapacityOn d E)⁻¹) :
    Tendsto π atTop (𝓝 (canonicalEquilibriumProbability d hd E hE hcap)) :=
  (tendsto_canonicalEquilibriumProbability_of_moving_carriers_and_energy
    d hd B E hB hE hcap hEB π hπB k hk hcarried henergy).1

end HarmonicMeasure.Potential


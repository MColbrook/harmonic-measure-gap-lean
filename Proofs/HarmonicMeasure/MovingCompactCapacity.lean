module

public import HarmonicMeasure.MovingNewtonianMinimizers

@[expose] public section


/-!
Convergence of capacities and equilibrium measures on moving compact sets. Energy bounds on supported probability measures give convergence of the normalised probabilities and their capacitary charges.
-/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

def canonicalCapacitaryFiniteMeasure (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) : FiniteMeasure (Euclidean d) := by
  have hfinite : IsFiniteMeasure (canonicalCapacitaryMeasure d hd K hK) := by
    obtain ⟨g,hfinite,_hdata⟩ := canonicalCapacitaryMeasure_source_data d hd K hK
    exact hfinite
  exact ⟨canonicalCapacitaryMeasure d hd K hK,hfinite⟩

set_option backward.isDefEq.respectTransparency false in
theorem capacities_equilibrium_and_charges_tendsto_of_energy_witnesses
    (d : ℕ) (hd : 3 ≤ d) (B E : Set (Euclidean d)) (hB : IsCompact B)
    (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0) (hEB : E⊆B)
    (K : ℕ → Set (Euclidean d)) (hK : ∀ n,IsCompact (K n))
    (hcapK : ∀ n,newtonianCapacityOn d (K n)≠0) (hKB : ∀ n,K n⊆B)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hclose : ∀ᶠ n in atTop,K n⊆Metric.cthickening (k n) E)
    (β : ℕ → ProbabilityMeasure (Euclidean d))
    (hβK : ∀ n,(β n : Measure (Euclidean d)) (K n)ᶜ=0)
    (hβI : limsup (fun n => newtonianEnergy d (β n : Measure (Euclidean d))) atTop ≤
      (newtonianCapacityOn d E)⁻¹) :
    Tendsto (fun n => newtonianCapacityOn d (K n)) atTop (𝓝 (newtonianCapacityOn d E)) ∧
    Tendsto (fun n => canonicalEquilibriumProbability d hd (K n) (hK n) (hcapK n))
      atTop (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
    Tendsto (fun n => canonicalCapacitaryFiniteMeasure d hd (K n) (hK n))
      atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) := by
  let η := fun n => canonicalEquilibriumProbability d hd (K n) (hK n) (hcapK n)
  let η₀ := canonicalEquilibriumProbability d hd E hE hcapE
  have hηB (n : ℕ) : (η n : Measure (Euclidean d)) Bᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr (hKB n))
      (canonicalEquilibriumProbability_carried d hd (K n) (hK n) (hcapK n))
  have hηclose : ∀ᶠ n in atTop,(η n : Measure (Euclidean d)) (Metric.cthickening (k n) E)ᶜ=0 := by
    filter_upwards [hclose] with n hn
    exact measure_mono_null (compl_subset_compl.mpr hn)
      (canonicalEquilibriumProbability_carried d hd (K n) (hK n) (hcapK n))
  have hIle (n : ℕ) : newtonianEnergy d (η n : Measure (Euclidean d)) ≤
      newtonianEnergy d (β n : Measure (Euclidean d)) :=
    canonicalEquilibriumProbability_minimal d hd (K n) (hK n) (hcapK n) (β n) (hβK n)
  have hηI : limsup (fun n => newtonianEnergy d (η n : Measure (Euclidean d))) atTop ≤
      (newtonianCapacityOn d E)⁻¹ :=
    (limsup_le_limsup (Eventually.of_forall hIle)).trans hβI
  obtain ⟨hηlim,hIlim⟩ := tendsto_canonicalEquilibriumProbability_of_moving_carriers_and_energy
    d hd B E hB hE hcapE hEB η hηB k hk hηclose hηI
  have hcaplim : Tendsto (fun n => newtonianCapacityOn d (K n)) atTop (𝓝 (newtonianCapacityOn d E)) := by
    have hi := tendsto_inv_iff.2 hIlim
    simpa only [η,canonicalEquilibriumProbability_energy,inv_inv] using hi
  refine ⟨hcaplim,hηlim,?_⟩
  have hEfin : newtonianCapacityOn d E≠∞ :=
    newtonianCapacityOn_ne_top d E hE (nonempty_of_newtonianCapacityOn_ne_zero d E hcapE)
  have hcapReal : Tendsto (fun n => (newtonianCapacityOn d (K n)).toReal) atTop
      (𝓝 (newtonianCapacityOn d E).toReal) := by
    simpa only [Function.comp_def] using (ENNReal.tendsto_toReal hEfin).comp hcaplim
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have htest := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto η₀ |>.comp hηlim
  have hmul := hcapReal.mul htest
  have heq (n : ℕ) : (∫ x,f x ∂canonicalCapacitaryMeasure d hd (K n) (hK n))=
      (newtonianCapacityOn d (K n)).toReal*(∫ x,f x ∂(η n : Measure (Euclidean d))) := by
    rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd (K n) (hK n) (hcapK n),
      integral_smul_measure,smul_eq_mul]
  have heq₀ : (∫ x,f x ∂canonicalCapacitaryMeasure d hd E hE)=
      (newtonianCapacityOn d E).toReal*(∫ x,f x ∂(η₀ : Measure (Euclidean d))) := by
    rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd E hE hcapE,
      integral_smul_measure,smul_eq_mul]
  change Tendsto (fun n => ∫ x,f x ∂canonicalCapacitaryMeasure d hd (K n) (hK n)) atTop
    (𝓝 (∫ x,f x ∂canonicalCapacitaryMeasure d hd E hE))
  simpa only [heq,heq₀,Function.comp_def] using hmul

end HarmonicMeasure.Potential

module

public import PositiveScaleCanonical
public import HarmonicMeasure.MovingCompactCapacity

@[expose] public section


/-! Genuine capacity, normalized canonical probability, finite capacitary
charge and energy limits after one fixed positive homothety. Each target is
the actual image compact set. Original weak/energy convergence is never
postulated for the scaled target; it follows from the actual transport laws. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential

theorem positiveHomothety_nonpolar (d : ℕ) (r : NNReal) (hr : r≠0)
    (K : Set (Euclidean d)) (hcap : newtonianCapacityOn d K≠0) :
    newtonianCapacityOn d ((positiveHomothety d 0 r hr) '' K)≠0 := by
  rw [newtonianCapacityOn_image_positiveHomothety]
  exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap

theorem positiveHomothety_capacity_tendsto (d : ℕ) (r : NNReal) (hr : r≠0)
    (K : ℕ → Set (Euclidean d)) (E : Set (Euclidean d))
    (hlim : Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E))) :
    Tendsto (fun j => newtonianCapacityOn d ((positiveHomothety d 0 r hr) '' K j))
      atTop (𝓝 (newtonianCapacityOn d ((positiveHomothety d 0 r hr) '' E))) := by
  have hc : (r : ENNReal)^(d-2)≠∞ := by finiteness
  have h := ((ENNReal.continuous_const_mul hc).tendsto (newtonianCapacityOn d E)).comp hlim
  simpa only [newtonianCapacityOn_image_positiveHomothety, Function.comp_def] using h

theorem positiveHomothety_canonical_probability_tendsto (d : ℕ) (hd : 3 ≤ d)
    (r : NNReal) (hr : r≠0) (K : ℕ → Set (Euclidean d))
    (hK : ∀ j, IsCompact (K j)) (hcapK : ∀ j, newtonianCapacityOn d (K j)≠0)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hlim : Tendsto (fun j => canonicalEquilibriumProbability d hd (K j) (hK j) (hcapK j))
      atTop (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE))) :
    Tendsto (fun j => canonicalEquilibriumProbability d hd ((positiveHomothety d 0 r hr) '' K j)
      ((hK j).image (positiveHomothety d 0 r hr).continuous)
      (positiveHomothety_nonpolar d r hr (K j) (hcapK j))) atTop
      (𝓝 (canonicalEquilibriumProbability d hd ((positiveHomothety d 0 r hr) '' E)
        (hE.image (positiveHomothety d 0 r hr).continuous) (positiveHomothety_nonpolar d r hr E hcapE))) := by
  let e := positiveHomothety d 0 r hr
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun j => canonicalEquilibriumProbability d hd (K j) (hK j) (hcapK j))
    (canonicalEquilibriumProbability d hd E hE hcapE) hlim e.continuous
  have heq (j : ℕ) := canonicalEquilibriumProbability_map_homeomorph_scaled d hd e r hr
    (positiveHomothety_edist d 0 r hr) (K j) (hK j) (hcapK j)
  have heq0 := canonicalEquilibriumProbability_map_homeomorph_scaled d hd e r hr
    (positiveHomothety_edist d 0 r hr) E hE hcapE
  simpa only [heq, heq0] using h

theorem positiveHomothety_canonical_finiteCharge_image (d : ℕ) (hd : 3 ≤ d)
    (r : NNReal) (hr : r≠0) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K≠0) :
    canonicalCapacitaryFiniteMeasure d hd ((positiveHomothety d 0 r hr) '' K)
      (hK.image (positiveHomothety d 0 r hr).continuous)=
      (r^(d-2)) • (canonicalCapacitaryFiniteMeasure d hd K hK).map (positiveHomothety d 0 r hr) := by
  apply FiniteMeasure.toMeasure_injective
  change canonicalCapacitaryMeasure d hd ((positiveHomothety d 0 r hr) '' K)
      (hK.image (positiveHomothety d 0 r hr).continuous)=
      (r^(d-2) : NNReal) • (canonicalCapacitaryMeasure d hd K hK).map (positiveHomothety d 0 r hr)
  have h := canonicalCapacitaryMeasure_image_homeomorph_scaled d hd (positiveHomothety d 0 r hr)
    r hr (positiveHomothety_edist d 0 r hr) K hK hcap
  rw [← Measure.coe_nnreal_smul, ENNReal.coe_pow]
  exact h

theorem positiveHomothety_canonical_charge_tendsto (d : ℕ) (hd : 3 ≤ d)
    (r : NNReal) (hr : r≠0) (K : ℕ → Set (Euclidean d))
    (hK : ∀ j, IsCompact (K j)) (hcapK : ∀ j, newtonianCapacityOn d (K j)≠0)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hlim : Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j) (hK j))
      atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE))) :
    Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd ((positiveHomothety d 0 r hr) '' K j)
      ((hK j).image (positiveHomothety d 0 r hr).continuous)) atTop
      (𝓝 (canonicalCapacitaryFiniteMeasure d hd ((positiveHomothety d 0 r hr) '' E)
        (hE.image (positiveHomothety d 0 r hr).continuous))) := by
  let e := positiveHomothety d 0 r hr
  have hMap := FiniteMeasure.tendsto_map_of_tendsto_of_continuous
    (fun j => canonicalCapacitaryFiniteMeasure d hd (K j) (hK j))
    (canonicalCapacitaryFiniteMeasure d hd E hE) hlim e.continuous
  have hMul := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (r^(d-2) : NNReal))
    atTop (𝓝 (r^(d-2) : NNReal))).smul hMap
  have heq (j : ℕ) := positiveHomothety_canonical_finiteCharge_image d hd r hr (K j) (hK j) (hcapK j)
  have heq0 := positiveHomothety_canonical_finiteCharge_image d hd r hr E hE hcapE
  simpa only [heq, heq0] using hMul

theorem positiveHomothety_canonical_energy_tendsto (d : ℕ) (hd : 3 ≤ d)
    (r : NNReal) (hr : r≠0) (K : ℕ → Set (Euclidean d))
    (hK : ∀ j, IsCompact (K j)) (hcapK : ∀ j, newtonianCapacityOn d (K j)≠0)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hlim : Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E))) :
    Tendsto (fun j => newtonianEnergy d
      (canonicalEquilibriumProbability d hd ((positiveHomothety d 0 r hr) '' K j)
        ((hK j).image (positiveHomothety d 0 r hr).continuous)
        (positiveHomothety_nonpolar d r hr (K j) (hcapK j)) : Measure (Euclidean d))) atTop
      (𝓝 (newtonianEnergy d (canonicalEquilibriumProbability d hd ((positiveHomothety d 0 r hr) '' E)
        (hE.image (positiveHomothety d 0 r hr).continuous) (positiveHomothety_nonpolar d r hr E hcapE) :
          Measure (Euclidean d)))) := by
  have hCap := positiveHomothety_capacity_tendsto d r hr K E hlim
  have hInv := tendsto_inv_iff.mpr hCap
  simpa only [canonicalEquilibriumProbability_energy] using hInv

end HarmonicMeasure.Potential

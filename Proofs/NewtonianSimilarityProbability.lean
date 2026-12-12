module

public import NewtonianSimilarity

@[expose] public section


/-! Genuine normalized equilibrium probabilities and capacitary charges
under actual similarities. The minimizing energy is transported by the
proved exact capacity law and the image probability is identified by the
previously proved uniqueness theorem, with no minimizer-identification input.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Potential

theorem canonicalEquilibriumProbability_map_homeomorph_scaled (d : ℕ) (hd : 3≤d)
    (e : Euclidean d ≃ₜ Euclidean d) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (e x) (e y)=(r : ENNReal)*edist x y)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    (canonicalEquilibriumProbability d hd K hK hcap).map e=
      canonicalEquilibriumProbability d hd (e '' K) (hK.image e.continuous)
        (by rw [newtonianCapacityOn_image_homeomorph_scaled d e r hr hdist K]
            exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap) := by
  let L := e '' K
  have hL : IsCompact L := hK.image e.continuous
  have hCap : newtonianCapacityOn d L=(r : ENNReal)^(d-2)*newtonianCapacityOn d K :=
    newtonianCapacityOn_image_homeomorph_scaled d e r hr hdist K
  have hCap0 : newtonianCapacityOn d L≠0 := by
    rw [hCap]
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap
  let π := canonicalEquilibriumProbability d hd K hK hcap
  let σ := π.map e
  have hs : (σ : Measure (Euclidean d)) Lᶜ=0 := by
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply e.continuous.measurable hL.isClosed.measurableSet.compl]
    have he : e ⁻¹' Lᶜ=Kᶜ := by
      rw [preimage_compl]
      congr 1
      exact preimage_image_eq _ e.injective
    rw [he]
    exact canonicalEquilibriumProbability_carried d hd K hK hcap
  have hI : newtonianEnergy d (σ : Measure (Euclidean d))=(newtonianCapacityOn d L)⁻¹ := by
    rw [ProbabilityMeasure.toMeasure_map,newtonianEnergy_map_edist_scaled d e e.continuous.measurable r hr hdist,
      canonicalEquilibriumProbability_energy d hd K hK hcap,hCap,
      ENNReal.mul_inv (Or.inl (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr))) (Or.inl (by finiteness))]
  obtain ⟨ν,hν,hUnique⟩ := existsUnique_newtonian_equilibrium_probability d hd L hL hCap0
  exact (hUnique σ ⟨hs,hI⟩).trans (hUnique (canonicalEquilibriumProbability d hd L hL hCap0)
    ⟨canonicalEquilibriumProbability_carried d hd L hL hCap0,
      canonicalEquilibriumProbability_energy d hd L hL hCap0⟩).symm

theorem canonicalCapacitaryMeasure_image_homeomorph_scaled (d : ℕ) (hd : 3≤d)
    (e : Euclidean d ≃ₜ Euclidean d) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (e x) (e y)=(r : ENNReal)*edist x y)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0) :
    canonicalCapacitaryMeasure d hd (e '' K) (hK.image e.continuous)=
      (r : ENNReal)^(d-2) • (canonicalCapacitaryMeasure d hd K hK).map e := by
  have hCap := newtonianCapacityOn_image_homeomorph_scaled d e r hr hdist K
  have hCap0 : newtonianCapacityOn d (e '' K)≠0 := by
    rw [hCap]
    exact mul_ne_zero (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)) hcap
  have hP := canonicalEquilibriumProbability_map_homeomorph_scaled d hd e r hr hdist K hK hcap
  rw [canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd (e '' K) (hK.image e.continuous) hCap0,
    ←hP,ProbabilityMeasure.toMeasure_map,
    canonicalCapacitaryMeasure_eq_capacity_smul_probability d hd K hK hcap,
    Measure.map_smul _ e.continuous.measurable.aemeasurable,smul_smul,hCap]

end HarmonicMeasure.Potential

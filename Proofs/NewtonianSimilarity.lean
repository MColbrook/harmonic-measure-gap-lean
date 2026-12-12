module

public import HarmonicMeasure.RieszEnergyTransport
public import NewtonianCanonicalProbability

@[expose] public section


/-!
Under a similarity the Newtonian energy and capacity scale by reciprocal powers. The product-energy transport in `RieszEnergyTransport` includes the infinite diagonal and also applies to sets of zero capacity.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Potential

variable {α β : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] [MetricSpace β] [MeasurableSpace β] [BorelSpace β]
  [SecondCountableTopology β]

theorem weightedRieszEnergy_map_edist_scaled (c : ℝ≥0∞) (q : ℕ)
    (f : α → β) (hf : Measurable f) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (f x) (f y)=(r : ENNReal)*edist x y)
    (μ : Measure α) [SFinite μ] :
    weightedRieszEnergy c q (μ.map f)=((r : ENNReal)^q)⁻¹*weightedRieszEnergy c q μ := by
  rw [weightedRieszEnergy_eq,rieszEnergy_map_edist_scaled q f hf r hr hdist μ,
    weightedRieszEnergy_eq]
  ac_rfl

theorem minimumWeightedRieszEnergy_le_scaled_map (c : ℝ≥0∞) (q : ℕ)
    (f : α → β) (hf : Measurable f) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (f x) (f y)=(r : ENNReal)*edist x y) :
    minimumWeightedRieszEnergy (α := β) c q ≤
      ((r : ENNReal)^q)⁻¹*minimumWeightedRieszEnergy (α := α) c q := by
  have hr0 : (r : ENNReal)^q≠0 := pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)
  have hrt : (r : ENNReal)^q≠⊤ := by finiteness
  unfold minimumWeightedRieszEnergy
  rw [ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.mpr hrt) (ENNReal.inv_ne_top.mpr hr0)]
  apply le_iInf
  intro μ
  calc
    _ ≤ weightedRieszEnergy c q ((μ.map f : ProbabilityMeasure β) : Measure β) := iInf_le _ (μ.map f)
    _ = _ := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact weightedRieszEnergy_map_edist_scaled c q f hf r hr hdist μ

theorem weightedRieszCapacity_scaled_map_lower (c : ℝ≥0∞) (q : ℕ)
    (f : α → β) (hf : Measurable f) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (f x) (f y)=(r : ENNReal)*edist x y) :
    (r : ENNReal)^q*weightedRieszCapacity (α := α) c q ≤
      weightedRieszCapacity (α := β) c q := by
  have hh := ENNReal.inv_le_inv.mpr (minimumWeightedRieszEnergy_le_scaled_map c q f hf r hr hdist)
  have hr0 : (r : ENNReal)^q≠0 := pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hr)
  have hrt : (r : ENNReal)^q≠⊤ := by finiteness
  simpa only [weightedRieszCapacity,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr hrt)) (Or.inl (ENNReal.inv_ne_top.mpr hr0)),
    inv_inv] using hh

theorem weightedRieszCapacity_eq_of_reciprocal_scaled_maps (c : ℝ≥0∞) (q : ℕ)
    (f : α → β) (hf : Measurable f) (g : β → α) (hg : Measurable g)
    (r s : NNReal) (hr : r≠0) (hs : s≠0)
    (hprod : (r : ENNReal)*(s : ENNReal)=1)
    (hfdist : ∀ x y,edist (f x) (f y)=(r : ENNReal)*edist x y)
    (hgdist : ∀ x y,edist (g x) (g y)=(s : ENNReal)*edist x y) :
    weightedRieszCapacity (α := β) c q =
      (r : ENNReal)^q*weightedRieszCapacity (α := α) c q := by
  apply le_antisymm ?_ (weightedRieszCapacity_scaled_map_lower c q f hf r hr hfdist)
  have hh := mul_le_mul' (le_rfl : (r : ENNReal)^q≤(r : ENNReal)^q)
    (weightedRieszCapacity_scaled_map_lower c q g hg s hs hgdist)
  simpa only [←mul_assoc,←mul_pow,hprod,one_pow,one_mul] using hh

theorem newtonianEnergy_map_edist_scaled (d : ℕ)
    (f : Euclidean d → Euclidean d) (hf : Measurable f) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (f x) (f y)=(r : ENNReal)*edist x y)
    (μ : Measure (Euclidean d)) [SFinite μ] :
    newtonianEnergy d (μ.map f)=((r : ENNReal)^(d-2))⁻¹*newtonianEnergy d μ :=
  weightedRieszEnergy_map_edist_scaled (newtonianCoefficient d) (d-2) f hf r hr hdist μ

theorem newtonianCapacityOn_image_homeomorph_scaled (d : ℕ)
    (e : Euclidean d ≃ₜ Euclidean d) (r : NNReal) (hr : r≠0)
    (hdist : ∀ x y,edist (e x) (e y)=(r : ENNReal)*edist x y)
    (K : Set (Euclidean d)) :
    newtonianCapacityOn d (e '' K)=(r : ENNReal)^(d-2)*newtonianCapacityOn d K := by
  let f : K → e '' K := fun x => ⟨e x,mem_image_of_mem e x.2⟩
  let g : e '' K → K := fun y => ⟨e.symm y,by
    obtain ⟨x,hx,hxy⟩ := y.2
    simpa only [←hxy,Homeomorph.symm_apply_apply] using hx⟩
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hprod : (r : ENNReal)*((r⁻¹ : NNReal) : ENNReal)=1 := by
    exact_mod_cast (mul_inv_cancel₀ hr : r*r⁻¹=1)
  have hfdist (x y : K) : edist (f x) (f y)=(r : ENNReal)*edist x y := hdist x y
  have hgdist (x y : e '' K) : edist (g x) (g y)=((r⁻¹ : NNReal) : ENNReal)*edist x y := by
    have hh := hdist (e.symm x) (e.symm y)
    simp only [Homeomorph.apply_symm_apply] at hh
    change edist (e.symm x) (e.symm y)=((r⁻¹ : NNReal) : ENNReal)*edist (x : Euclidean d) y
    rw [hh]
    rw [←mul_assoc,mul_comm ((r⁻¹ : NNReal) : ENNReal),hprod,one_mul]
  exact weightedRieszCapacity_eq_of_reciprocal_scaled_maps (newtonianCoefficient d) (d-2)
    f hf.measurable g hg.measurable r r⁻¹ hr (inv_ne_zero hr) hprod hfdist hgdist

end HarmonicMeasure.Potential

module

public import RieszTransport

@[expose] public section


/-!
Ambient Newtonian equilibrium existence, actual energy minimality, and complete
capacitary-mass normalization. No uniqueness, pointwise potential bound,
quasi-everywhere equality, distributional Laplacian or Brownian identification
is asserted here.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

variable {α : Type*} [MetricSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α]

theorem weightedRieszCapacity_eq_zero_of_isEmpty [IsEmpty α] (c : ℝ≥0∞) (q : ℕ) :
    weightedRieszCapacity (α := α) c q = 0 := by
  have hU : (univ : Set α) = ∅ := by
    ext x
    exact isEmptyElim x
  letI : IsEmpty (ProbabilityMeasure α) := ⟨fun ν => by
    have h : (0 : ℝ≥0∞) = 1 := by
      calc
        0 = (ν : Measure α) univ := by rw [hU, measure_empty]
        _ = 1 := measure_univ
    exact zero_ne_one h⟩
  simp [weightedRieszCapacity, minimumWeightedRieszEnergy]

@[simp] theorem newtonianCapacityOn_empty (d : ℕ) :
    newtonianCapacityOn d (∅ : Set (Euclidean d)) = 0 :=
  weightedRieszCapacity_eq_zero_of_isEmpty (newtonianCoefficient d) (d - 2)

theorem nonempty_of_newtonianCapacityOn_ne_zero (d : ℕ) (K : Set (Euclidean d))
    (hcap : newtonianCapacityOn d K ≠ 0) : K.Nonempty := by
  by_contra hne
  have hK : K = ∅ := by
    ext x
    exact ⟨fun hx => False.elim (hne ⟨x, hx⟩), fun hx => False.elim hx⟩
  exact hcap (hK ▸ newtonianCapacityOn_empty d)

def newtonianPotential (d : ℕ) (μ : Measure (Euclidean d)) (x : Euclidean d) : ℝ≥0∞ :=
  ∫⁻ y, newtonianKernel d x y ∂μ

theorem newtonianEnergy_eq_lintegral_potential (d : ℕ)
    (μ : Measure (Euclidean d)) [SFinite μ] :
    newtonianEnergy d μ = ∫⁻ x, newtonianPotential d μ x ∂μ := by
  have hk : Measurable (fun z : Euclidean d × Euclidean d =>
      newtonianKernel d z.1 z.2) :=
    measurable_const.mul (rieszKernel_continuous (α := Euclidean d) (d - 2)).measurable
  exact lintegral_prod _ hk.aemeasurable

/-- Every ambient supported probability is a genuine competitor for subtype capacity. -/
theorem weightedMinimum_le_energy_of_supported (c : ℝ≥0∞) (q : ℕ)
    (K : Set α) (hK : MeasurableSet K) (ν : ProbabilityMeasure α)
    (hsupport : (ν : Measure α) Kᶜ = 0) :
    minimumWeightedRieszEnergy (α := K) c q ≤ weightedRieszEnergy c q (ν : Measure α) := by
  have hmass : (ν : Measure α) K = 1 := by
    simpa only [hsupport, add_zero, measure_univ] using
      (measure_add_measure_compl (μ := (ν : Measure α)) hK)
  let σ : ProbabilityMeasure K :=
    ⟨Measure.comap (Subtype.val : K → α) (ν : Measure α), ⟨by
      rw [comap_subtype_coe_apply hK]
      simpa using hmass⟩⟩
  have hνae : ∀ᵐ x ∂(ν : Measure α), x ∈ K := ae_iff.mpr hsupport
  have hrestrict : (ν : Measure α).restrict K = ν :=
    Measure.restrict_eq_self_of_ae_mem hνae
  have hmap : Measure.map (Subtype.val : K → α) (σ : Measure K) = ν := by
    change Measure.map (Subtype.val : K → α)
      (Measure.comap (Subtype.val : K → α) (ν : Measure α)) = ν
    rw [map_comap_subtype_coe hK, hrestrict]
  have hiso : Isometry (Subtype.val : K → α) := fun _ _ => rfl
  calc
    minimumWeightedRieszEnergy (α := K) c q ≤ weightedRieszEnergy c q (σ : Measure K) :=
      iInf_le _ σ
    _ = weightedRieszEnergy c q (Measure.map (Subtype.val : K → α) (σ : Measure K)) :=
      (weightedRieszEnergy_map_isometry c q _ hiso σ).symm
    _ = weightedRieszEnergy c q (ν : Measure α) := by rw [hmap]

theorem newtonianMinimum_le_energy_of_supported (d : ℕ)
    (K : Set (Euclidean d)) (hK : MeasurableSet K) (ν : ProbabilityMeasure (Euclidean d))
    (hsupport : (ν : Measure (Euclidean d)) Kᶜ = 0) :
    (newtonianCapacityOn d K)⁻¹ ≤ newtonianEnergy d (ν : Measure (Euclidean d)) := by
  simpa only [newtonianCapacityOn, weightedRieszCapacity, inv_inv, newtonianEnergy] using
    weightedMinimum_le_energy_of_supported (newtonianCoefficient d) (d - 2) K hK ν hsupport

/-- A compact nonpolar set has actual ambient minimizing and capacitary measures,
with all mass, energy, finiteness and normalization identities proved. -/
theorem exists_newtonian_equilibrium_pair (d : ℕ) (K : Set (Euclidean d))
    (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    ∃ μ : ProbabilityMeasure (Euclidean d), ∃ e : Measure (Euclidean d),
      (μ : Measure (Euclidean d)) Kᶜ = 0 ∧ e Kᶜ = 0 ∧ IsFiniteMeasure e ∧
      e univ = newtonianCapacityOn d K ∧
      e = newtonianCapacityOn d K • (μ : Measure (Euclidean d)) ∧
      (newtonianCapacityOn d K)⁻¹ • e = (μ : Measure (Euclidean d)) ∧
      newtonianEnergy d (μ : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹ ∧
      newtonianEnergy d (μ : Measure (Euclidean d)) ≠ ∞ ∧
      newtonianEnergy d e = newtonianCapacityOn d K ∧
      ∀ ν : ProbabilityMeasure (Euclidean d), (ν : Measure (Euclidean d)) Kᶜ = 0 →
        newtonianEnergy d (μ : Measure (Euclidean d)) ≤ newtonianEnergy d (ν : Measure (Euclidean d)) := by
  have hne := nonempty_of_newtonianCapacityOn_ne_zero d K hcap
  have hcfin := newtonianCapacityOn_ne_top d K hK hne
  obtain ⟨μ, hμsupport, hμenergy⟩ := exists_ambient_newtonian_equilibrium d K hK hne
  let e : Measure (Euclidean d) := newtonianCapacityOn d K • (μ : Measure (Euclidean d))
  have hemass : e univ = newtonianCapacityOn d K := by simp [e]
  have hefinite : IsFiniteMeasure e := ⟨by rw [hemass]; exact lt_top_iff_ne_top.mpr hcfin⟩
  refine ⟨μ, e, hμsupport, ?_, hefinite, hemass, rfl, ?_, hμenergy, ?_, ?_, ?_⟩
  · simp [e, Measure.smul_apply, hμsupport]
  · change (newtonianCapacityOn d K)⁻¹ •
      (newtonianCapacityOn d K • (μ : Measure (Euclidean d))) = μ
    rw [smul_smul, ENNReal.inv_mul_cancel hcap hcfin, one_smul]
  · rw [hμenergy]
    exact ENNReal.inv_ne_top.mpr hcap
  · change weightedRieszEnergy (newtonianCoefficient d) (d - 2)
      (newtonianCapacityOn d K • (μ : Measure (Euclidean d))) = newtonianCapacityOn d K
    rw [weightedRieszEnergy_smul, ← newtonianEnergy, hμenergy]
    simp only [pow_two, mul_assoc, ENNReal.mul_inv_cancel hcap hcfin, mul_one]
  · intro ν hν
    rw [hμenergy]
    exact newtonianMinimum_le_energy_of_supported d K hK.isClosed.measurableSet ν hν

end HarmonicMeasure.Potential



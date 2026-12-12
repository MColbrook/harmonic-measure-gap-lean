module

public import NewtonianBasic

@[expose] public section


/-!
Isometric transport, actual ambient equilibrium probabilities, and
noncharging of measurable polar sets by finite-energy finite measures.
The polar-set result uses the concrete reciprocal infimum capacity;
it does not assume an equilibrium-potential exceptional-set theorem.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

variable {α β : Type*}
  [MetricSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  [MetricSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]

theorem rieszEnergy_map_isometry (q : ℕ) (f : α → β) (hf : Isometry f)
    (μ : Measure α) [SFinite μ] :
    rieszEnergy q (Measure.map f μ) = rieszEnergy q μ := by
  unfold rieszEnergy
  rw [Measure.map_prod_map μ μ hf.continuous.measurable hf.continuous.measurable]
  have hm : Measurable (Prod.map f f) :=
    (hf.continuous.measurable.comp measurable_fst).prodMk
      (hf.continuous.measurable.comp measurable_snd)
  rw [lintegral_map (g := Prod.map f f)
    (rieszKernel_continuous (α := β) q).measurable hm]
  apply lintegral_congr
  intro z
  change (edist (f z.1) (f z.2) ^ q)⁻¹ = (edist z.1 z.2 ^ q)⁻¹
  rw [hf.edist_eq]

theorem weightedRieszEnergy_map_isometry (c : ℝ≥0∞) (q : ℕ) (f : α → β)
    (hf : Isometry f) (μ : Measure α) [SFinite μ] :
    weightedRieszEnergy c q (Measure.map f μ) = weightedRieszEnergy c q μ := by
  rw [weightedRieszEnergy_eq, rieszEnergy_map_isometry q f hf μ, weightedRieszEnergy_eq]

theorem minimumWeightedRieszEnergy_mono_isometry (c : ℝ≥0∞) (q : ℕ)
    (f : α → β) (hf : Isometry f) :
    minimumWeightedRieszEnergy (α := β) c q ≤
      minimumWeightedRieszEnergy (α := α) c q := by
  apply le_iInf
  intro μ
  calc
    minimumWeightedRieszEnergy (α := β) c q ≤
        weightedRieszEnergy c q ((μ.map f) : Measure β) := iInf_le _ (μ.map f)
    _ = weightedRieszEnergy c q (μ : Measure α) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact weightedRieszEnergy_map_isometry c q f hf μ

theorem weightedRieszCapacity_mono_isometry (c : ℝ≥0∞) (q : ℕ)
    (f : α → β) (hf : Isometry f) :
    weightedRieszCapacity (α := α) c q ≤ weightedRieszCapacity (α := β) c q :=
  ENNReal.inv_le_inv.mpr (minimumWeightedRieszEnergy_mono_isometry c q f hf)

theorem newtonianCapacityOn_mono (d : ℕ) {K L : Set (Euclidean d)} (hKL : K ⊆ L) :
    newtonianCapacityOn d K ≤ newtonianCapacityOn d L := by
  let f : K → L := fun x => ⟨x.1, hKL x.2⟩
  have hf : Isometry f := fun _ _ => rfl
  exact weightedRieszCapacity_mono_isometry (newtonianCoefficient d) (d - 2) f hf

theorem weightedRieszEnergy_mono (c : ℝ≥0∞) (q : ℕ)
    {μ ν : Measure α} [SFinite ν] (h : μ ≤ ν) :
    weightedRieszEnergy c q μ ≤ weightedRieszEnergy c q ν := by
  rw [weightedRieszEnergy_eq, weightedRieszEnergy_eq]
  exact mul_le_mul' le_rfl (rieszEnergy_mono q h)

/-- A positive-mass restriction of an actual finite-energy measure produces
a finite-energy probability on the set, and hence positive capacity. -/
theorem weightedCapacity_ne_zero_of_finiteEnergy (c : ℝ≥0∞) (q : ℕ)
    (μ : Measure α) [IsFiniteMeasure μ] (hE : weightedRieszEnergy c q μ ≠ ∞)
    (K : Set α) (hK : MeasurableSet K) (hmass : μ K ≠ 0) :
    weightedRieszCapacity (α := K) c q ≠ 0 := by
  let ρ : Measure K := Measure.comap (Subtype.val : K → α) μ
  have hρmass : ρ univ = μ K := by
    change (Measure.comap (Subtype.val : K → α) μ) univ = μ K
    rw [comap_subtype_coe_apply hK μ]
    simp
  letI : IsFiniteMeasure ρ := ⟨by rw [hρmass]; exact measure_lt_top μ K⟩
  let ν : ProbabilityMeasure K :=
    ⟨(μ K)⁻¹ • ρ, ⟨by
      rw [Measure.smul_apply, hρmass, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hmass (measure_ne_top μ K)⟩⟩
  have hiso : Isometry (Subtype.val : K → α) := fun _ _ => rfl
  have hρmap : Measure.map (Subtype.val : K → α) ρ = μ.restrict K :=
    map_comap_subtype_coe hK μ
  have hρE : weightedRieszEnergy c q ρ ≤ weightedRieszEnergy c q μ := by
    calc
      weightedRieszEnergy c q ρ =
          weightedRieszEnergy c q (Measure.map (Subtype.val : K → α) ρ) :=
        (weightedRieszEnergy_map_isometry c q _ hiso ρ).symm
      _ = weightedRieszEnergy c q (μ.restrict K) := by rw [hρmap]
      _ ≤ weightedRieszEnergy c q μ :=
        weightedRieszEnergy_mono c q Measure.restrict_le_self
  have hρfin : weightedRieszEnergy c q ρ ≠ ∞ :=
    ne_of_lt (hρE.trans_lt (lt_top_iff_ne_top.mpr hE))
  have hνfin : weightedRieszEnergy c q (ν : Measure K) ≠ ∞ := by
    change weightedRieszEnergy c q ((μ K)⁻¹ • ρ) ≠ ∞
    rw [weightedRieszEnergy_smul]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hmass)) hρfin
  apply ENNReal.inv_ne_zero.mpr
  exact ne_of_lt ((iInf_le _ ν).trans_lt (lt_top_iff_ne_top.mpr hνfin))

/-- Finite-energy finite measures give zero mass to every measurable polar set. -/
theorem finiteEnergy_measure_polar_zero (c : ℝ≥0∞) (q : ℕ)
    (μ : Measure α) [IsFiniteMeasure μ] (hE : weightedRieszEnergy c q μ ≠ ∞)
    (K : Set α) (hK : MeasurableSet K)
    (hpolar : weightedRieszCapacity (α := K) c q = 0) :
    μ K = 0 := by
  by_contra hmass
  exact (weightedCapacity_ne_zero_of_finiteEnergy c q μ hE K hK hmass) hpolar

/-- The compact minimizing probability pushed into the actual ambient Euclidean space.
The resulting energy identity uses the explicit Newtonian factor. -/
theorem exists_ambient_newtonian_equilibrium (d : ℕ) (K : Set (Euclidean d))
    (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure (Euclidean d), (μ : Measure (Euclidean d)) Kᶜ = 0 ∧
      newtonianEnergy d (μ : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹ := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : Nonempty K := hne.to_subtype
  let σ : ProbabilityMeasure K := rieszEquilibrium (α := K) (d - 2)
  let μ : ProbabilityMeasure (Euclidean d) := σ.map Subtype.val
  have hiso : Isometry (Subtype.val : K → Euclidean d) := fun _ _ => rfl
  refine ⟨μ, ?_, ?_⟩
  · change (Measure.map (Subtype.val : K → Euclidean d) (σ : Measure K)) Kᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hK.isClosed.measurableSet.compl]
    simp
  · change weightedRieszEnergy (newtonianCoefficient d) (d - 2)
      (Measure.map (Subtype.val : K → Euclidean d) (σ : Measure K)) =
      (weightedRieszCapacity (α := K) (newtonianCoefficient d) (d - 2))⁻¹
    rw [weightedRieszEnergy_map_isometry _ _ _ hiso]
    exact (weightedEquilibrium_energy (newtonianCoefficient d) (d - 2)).trans (by
      simp only [weightedRieszCapacity, inv_inv])

theorem finiteNewtonianEnergy_measure_polar_zero (d : ℕ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ] (hE : newtonianEnergy d μ ≠ ∞)
    (K : Set (Euclidean d)) (hK : MeasurableSet K) (hpolar : newtonianCapacityOn d K = 0) :
    μ K = 0 :=
  finiteEnergy_measure_polar_zero (newtonianCoefficient d) (d - 2) μ hE K hK hpolar

end HarmonicMeasure.Potential



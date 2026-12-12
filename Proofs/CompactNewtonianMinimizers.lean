module

public import CompactMinimumConvergence
public import NewtonianCanonicalProbability
public import EnergySemicontinuity

@[expose] public section


/-! Actual supported probability lifting and convergence of asymptotic
Newtonian minimizers on a compact carrier. Compactness is applied to
ProbabilityMeasure K on the actual compact subtype, not inferred merely
from closedness in the noncompact ambient probability space. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

def carriedProbabilityLift {X : Type*} [MeasurableSpace X] (K : Set X)
    (hK : MeasurableSet K) (π : ProbabilityMeasure X)
    (hs : (π : Measure X) Kᶜ = 0) : ProbabilityMeasure K :=
  ⟨Measure.comap (Subtype.val : K → X) (π : Measure X), by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply hK]
    have hmass : (π : Measure X) K = 1 := by
      simpa only [hs, add_zero, measure_univ] using
        (measure_add_measure_compl (μ := (π : Measure X)) hK)
    simpa using hmass⟩

theorem carriedProbabilityLift_map {X : Type*} [MeasurableSpace X] (K : Set X)
    (hK : MeasurableSet K) (π : ProbabilityMeasure X)
    (hs : (π : Measure X) Kᶜ = 0) :
    (carriedProbabilityLift K hK π hs).map (Subtype.val : K → X) = π := by
  apply Subtype.ext
  change Measure.map (Subtype.val : K → X)
    (Measure.comap (Subtype.val : K → X) (π : Measure X)) = π
  rw [map_comap_subtype_coe hK, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs)]

theorem probability_map_subtype_carried {X : Type*} [MeasurableSpace X]
    (K : Set X) (hK : MeasurableSet K) (σ : ProbabilityMeasure K) :
    (σ.map (Subtype.val : K → X) : Measure X) Kᶜ = 0 := by
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_subtype_coe hK.compl]
  simp

theorem tendsto_canonicalEquilibriumProbability_of_energy_bounds
    {ι : Type*} {l : Filter ι}
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K ≠ 0)
    (π : ι → ProbabilityMeasure (Euclidean d))
    (hs : ∀ n, (π n : Measure (Euclidean d)) Kᶜ = 0)
    (b : ι → ℝ≥0∞) (hb : Tendsto b l (𝓝 (newtonianCapacityOn d K)⁻¹))
    (hbound : ∀ n, newtonianEnergy d (π n : Measure (Euclidean d)) ≤ b n) :
    Tendsto π l (𝓝 (canonicalEquilibriumProbability d hd K hK hcap)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let π₀ := canonicalEquilibriumProbability d hd K hK hcap
  have hs₀ : (π₀ : Measure (Euclidean d)) Kᶜ = 0 :=
    canonicalEquilibriumProbability_carried d hd K hK hcap
  let σ₀ := carriedProbabilityLift K hK.measurableSet π₀ hs₀
  let σ : ι → ProbabilityMeasure K := fun n => carriedProbabilityLift K hK.measurableSet (π n) (hs n)
  let F : ProbabilityMeasure K → ℝ≥0∞ := fun η =>
    newtonianEnergy d (η.map (Subtype.val : K → Euclidean d) : Measure (Euclidean d))
  have hF : LowerSemicontinuous F := lowerSemicontinuous_ambient_newtonianEnergy d hd K hK
  have hF₀ : F σ₀ = (newtonianCapacityOn d K)⁻¹ := by
    change newtonianEnergy d ((carriedProbabilityLift K hK.measurableSet π₀ hs₀).map
      (Subtype.val : K → Euclidean d) : Measure (Euclidean d)) = _
    rw [carriedProbabilityLift_map]
    exact canonicalEquilibriumProbability_energy d hd K hK hcap
  have huniq (η : ProbabilityMeasure K) (hη : F η ≤ F σ₀) : η = σ₀ := by
    let ρ := η.map (Subtype.val : K → Euclidean d)
    have hρs : (ρ : Measure (Euclidean d)) Kᶜ = 0 := probability_map_subtype_carried K hK.measurableSet η
    have hE : newtonianEnergy d (ρ : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹ := by
      apply le_antisymm
      · exact hη.trans_eq hF₀
      · exact newtonianMinimum_le_energy_of_supported d K hK.measurableSet ρ hρs
    have hExist := existsUnique_newtonian_equilibrium_probability d hd K hK hcap
    have hρ : ρ = π₀ := hExist.unique ⟨hρs, hE⟩
      ⟨hs₀, canonicalEquilibriumProbability_energy d hd K hK hcap⟩
    apply Subtype.ext
    apply (MeasurableEmbedding.subtype_coe hK.measurableSet).map_injective
    have hm : η.map (Subtype.val : K → Euclidean d) =
        σ₀.map (Subtype.val : K → Euclidean d) := by
      exact hρ.trans (carriedProbabilityLift_map K hK.measurableSet π₀ hs₀).symm
    exact congrArg (fun η : ProbabilityMeasure (Euclidean d) => (η : Measure (Euclidean d))) hm
  have hbound' (n : ι) : F (σ n) ≤ b n := by
    change newtonianEnergy d ((carriedProbabilityLift K hK.measurableSet (π n) (hs n)).map
      (Subtype.val : K → Euclidean d) : Measure (Euclidean d)) ≤ b n
    rw [carriedProbabilityLift_map]
    exact hbound n
  have hlim := tendsto_of_compact_lowerSemicontinuous_unique_minimum F hF σ₀ huniq σ b
    (by simpa only [hF₀] using hb) hbound'
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous σ σ₀ hlim
    (continuous_subtype_val : Continuous (Subtype.val : K → Euclidean d))
  simpa only [σ, σ₀, carriedProbabilityLift_map, π₀] using hm

theorem tendsto_canonicalEquilibriumProbability_of_eventual_energy_bounds
    {ι : Type*} {l : Filter ι}
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Euclidean d)) (hK : IsCompact K)
    (hcap : newtonianCapacityOn d K ≠ 0)
    (π : ι → ProbabilityMeasure (Euclidean d))
    (hs : ∀ n, (π n : Measure (Euclidean d)) Kᶜ = 0)
    (b : ι → ℝ≥0∞) (hb : Tendsto b l (𝓝 (newtonianCapacityOn d K)⁻¹))
    (hbound : ∀ᶠ n in l, newtonianEnergy d (π n : Measure (Euclidean d)) ≤ b n) :
    Tendsto π l (𝓝 (canonicalEquilibriumProbability d hd K hK hcap)) := by
  apply tendsto_canonicalEquilibriumProbability_of_energy_bounds d hd K hK hcap π hs
    (fun n => max (b n) (newtonianEnergy d (π n : Measure (Euclidean d))))
  · apply hb.congr'
    filter_upwards [hbound] with n hn
    exact (max_eq_left hn).symm
  · intro n
    exact le_max_right _ _


end HarmonicMeasure.Potential

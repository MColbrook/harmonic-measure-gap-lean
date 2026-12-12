module

public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section


/-! The genuine weakly closed set of probabilities carried by a closed set.
This uses the actual Portmanteau inequality, including empty carrying sets. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Potential
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

 theorem isClosed_probabilities_carried (A : Set X) (hA : IsClosed A) :
    IsClosed {μ : ProbabilityMeasure X | (μ : Measure X) Aᶜ=0} := by
  apply isClosed_iff_clusterPt.mpr
  intro μ hμ
  let S : Set (ProbabilityMeasure X) := {ν | (ν : Measure X) Aᶜ=0}
  let L : Filter (ProbabilityMeasure X) := 𝓝 μ⊓𝓟 S
  letI : NeBot L := hμ
  have ht : Tendsto (fun ν : ProbabilityMeasure X => ν) L (𝓝 μ) := inf_le_left
  have he : ∀ᶠ ν in L,ν∈S := by
    change S∈𝓝 μ⊓𝓟 S
    exact Filter.mem_inf_iff.mpr ⟨univ,Filter.univ_mem,S,by simp,by simp⟩
  have heq : ∀ᶠ (ν : ProbabilityMeasure X) in L,(ν : Measure X) A=1 := by
    filter_upwards [he] with ν hν
    have hh := measure_add_measure_compl (μ := (ν : Measure X)) hA.measurableSet
    change (ν : Measure X) Aᶜ=0 at hν
    simpa only [hν,add_zero,measure_univ] using hh
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hA
  rw [limsup_congr heq,limsup_const] at hp
  have hmass : (μ : Measure X) A=1 := le_antisymm
    (by simpa only [measure_univ] using measure_mono (μ := (μ : Measure X)) (subset_univ A)) hp
  change (μ : Measure X) Aᶜ=0
  rw [measure_compl hA.measurableSet (measure_ne_top (μ : Measure X) A),measure_univ,hmass,tsub_self]

end HarmonicMeasure.Potential

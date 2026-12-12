module

public import HarmonicMeasure.LimsupEnergyBudgets
public import HarmonicMeasure.CompactProbabilitySupport
public import HarmonicMeasure.DyadicRadii
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section


/-! Genuine weak convergence with moving approximate carriers. The compact
probability space is explicit. Closed dyadic neighbourhood constraints are
proved weakly closed using the actual Portmanteau theorem. Their intersection
is the literal closed target carrier. No unsupported fixed-carrier lifting of
laws living outside that carrier is performed. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem iInter_cthickening_dyadic_eq {Y : Type*} [MetricSpace Y]
    (E : Set Y) (hE : IsClosed E) :
    (⋂ j : ℕ,Metric.cthickening (dyadicRadius j) E)=E := by
  have hzero : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  apply subset_antisymm
  · intro y hy
    have hc : y∈closure E := by
      rw [Metric.closure_eq_iInter_cthickening]
      apply mem_iInter.mpr
      intro δ
      apply mem_iInter.mpr
      intro hδ
      obtain ⟨j,hj⟩ := (hzero.eventually (gt_mem_nhds hδ)).exists
      exact Metric.cthickening_mono hj.le E (mem_iInter.mp hy j)
    simpa only [hE.closure_eq] using hc
  · intro y hy
    exact mem_iInter.mpr (fun _ => Metric.self_subset_cthickening E hy)

 theorem tendsto_probability_of_moving_carrier_energy_limsup
    {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompactSpace X] [MetricSpace Y]
    (f : X → Y) (hf : Continuous f) (E : Set Y) (hE : IsClosed E)
    (F : ProbabilityMeasure X → ENNReal) (hF : LowerSemicontinuous F)
    (π₀ : ProbabilityMeasure X) (hπ₀ : (π₀ : Measure X) (f ⁻¹' E)ᶜ=0)
    (hunique : ∀ π : ProbabilityMeasure X,(π : Measure X) (f ⁻¹' E)ᶜ=0 →
      F π ≤ F π₀ → π=π₀)
    (π : ℕ → ProbabilityMeasure X) (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hcarried : ∀ᶠ n in atTop,(π n : Measure X) (f ⁻¹' Metric.cthickening (k n) E)ᶜ=0)
    (henergy : limsup (fun n => F (π n)) atTop ≤ F π₀) :
    Tendsto π atTop (𝓝 π₀) := by
  let A := fun j : ℕ => {ρ : ProbabilityMeasure X |
    (ρ : Measure X) (f ⁻¹' Metric.cthickening (dyadicRadius j) E)ᶜ=0}
  have hA (j : ℕ) : IsClosed (A j) :=
    isClosed_probabilities_carried _ (Metric.isClosed_cthickening.preimage hf)
  have hmono : Antitone A := by
    intro j m hjm ρ hρ
    exact measure_mono_null (compl_subset_compl.mpr (preimage_mono
      (Metric.cthickening_mono (dyadicRadius_antitone hjm) E))) hρ
  have hπ₀A (j : ℕ) : π₀∈A j :=
    measure_mono_null (compl_subset_compl.mpr (preimage_mono (Metric.self_subset_cthickening E))) hπ₀
  have huniq (ρ : ProbabilityMeasure X) (hρ : ∀ j,ρ∈A j) (hener : F ρ ≤ F π₀) : ρ=π₀ := by
    apply hunique ρ ?_ hener
    rw [←iInter_cthickening_dyadic_eq E hE,preimage_iInter,compl_iInter]
    exact measure_iUnion_null hρ
  have hcarrier (j : ℕ) : ∀ᶠ n in atTop,π n∈A j := by
    filter_upwards [hcarried,hk.eventually (gt_mem_nhds (dyadicRadius_pos j))] with n hn hkn
    exact measure_mono_null (compl_subset_compl.mpr (preimage_mono
      (Metric.cthickening_mono hkn.le E))) hn
  exact tendsto_of_compact_constrained_energy_limsup F hF π₀ A hA hmono hπ₀A huniq π hcarrier henergy

end HarmonicMeasure.Potential

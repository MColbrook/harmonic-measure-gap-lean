module

public import BrownianPotentialExcessive
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


/-! Finite-horizon hitting of a closed set is the decreasing limit of
actual closed-neighbourhood hitting events. The topological proof uses the
compact continuous path segment, not a transience assumption or an unproved
continuity assertion for hitting times. Mathlib supplies compact/closed-set
separation and actual measure continuity from above. -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Markov

theorem hitsSetBy_cthickening_iInter {E : Type*} [MetricSpace E]
    (K : Set E) (hK : IsClosed K) (T : ℝ≥0) :
    (⋂ n : ℕ, MarkovProcess.ContinuousPath.hitsSetBy T
      (cthickening (1 / ((n : ℝ) + 1)) K)) = MarkovProcess.ContinuousPath.hitsSetBy T K := by
  ext omega
  constructor
  · intro hall
    by_contra hnot
    let A : Set E := omega '' Icc (0 : ℝ≥0) T
    have hA : IsCompact A := isCompact_Icc.image omega.continuous
    have hdis : Disjoint A K := by
      apply disjoint_left.mpr
      rintro z ⟨s, hs, rfl⟩ hz
      exact hnot ⟨⟨s, hs.2⟩, hz⟩
    obtain ⟨δ, hδ, hdisδ⟩ := hdis.exists_cthickenings hA hK
    obtain ⟨N, hN⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (gt_mem_nhds hδ)).exists
    obtain ⟨s, hs⟩ := mem_iInter.mp hall N
    have hsA : omega s ∈ A := ⟨s, ⟨bot_le, s.property⟩, rfl⟩
    exact disjoint_left.mp hdisδ (self_subset_cthickening A hsA)
      (cthickening_mono (le_of_lt hN) K hs)
  · rintro ⟨s, hs⟩
    apply mem_iInter.mpr
    intro n
    exact ⟨s, self_subset_cthickening K hs⟩

theorem measure_hitsSetBy_cthickening_tendsto {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : Measure (MarkovProcess.ContinuousPath E)) [IsFiniteMeasure Q]
    (K : Set E) (hK : IsClosed K) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => Q (MarkovProcess.ContinuousPath.hitsSetBy T
      (cthickening (1 / ((n : ℝ) + 1)) K))) atTop
      (𝓝 (Q (MarkovProcess.ContinuousPath.hitsSetBy T K))) := by
  let A : ℕ → Set (MarkovProcess.ContinuousPath E) := fun n =>
    MarkovProcess.ContinuousPath.hitsSetBy T (cthickening (1 / ((n : ℝ) + 1)) K)
  have hAeq (n : ℕ) : A n = {omega |
      MarkovProcess.ContinuousPath.exitTime (cthickening (1 / ((n : ℝ) + 1)) K)ᶜ omega ≤ (T : ℝ≥0∞)} := by
    ext omega
    change omega ∈ MarkovProcess.ContinuousPath.hitsSetBy T
      (cthickening (1 / ((n : ℝ) + 1)) K) ↔ _
    have hOpen : IsOpen (cthickening (1 / ((n : ℝ) + 1)) K)ᶜ :=
      isClosed_cthickening.isOpen_compl
    simpa only [mem_ofPred_eq, compl_compl] using
      (MarkovProcess.ContinuousPath.exitTime_le_iff_mem_hitsSetBy _ hOpen T omega).symm
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    rw [hAeq n]
    exact measurableSet_le
      (MarkovProcess.ContinuousPath.measurable_exitTime _ isClosed_cthickening.isOpen_compl)
      measurable_const
  have hτ : Antitone (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    intro n m hnm
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hanti : Antitone A := by
    intro n m hnm omega homega
    obtain ⟨s, hs⟩ := homega
    exact ⟨s, cthickening_mono (hτ hnm) K hs⟩
  have hi : (⋂ n, A n) = MarkovProcess.ContinuousPath.hitsSetBy T K :=
    hitsSetBy_cthickening_iInter K hK T
  have ht := tendsto_measure_iInter_atTop (μ := Q)
    (fun n => (hAm n).nullMeasurableSet) hanti ⟨0, measure_ne_top Q _⟩
  simpa only [Function.comp_def, hi, A] using ht


end HarmonicMeasure.Markov

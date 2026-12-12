module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section


/-! Actual convergence of asymptotic minimizers on a compact space. A lower
semicontinuous energy and a unique minimum are enough: on the compact closed
complement of any neighbourhood, an attained minimum has a strict energy
gap. This is a general topological lemma; its concrete Newtonian hypotheses
are discharged by actual energy semicontinuity and minimizing uniqueness.
-/

noncomputable section
open Set Filter
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem tendsto_of_compact_lowerSemicontinuous_unique_minimum
    {ι : Type*} {l : Filter ι}
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → ℝ≥0∞) (hF : LowerSemicontinuous F) (x₀ : X)
    (hunique : ∀ x, F x ≤ F x₀ → x = x₀)
    (u : ι → X) (b : ι → ℝ≥0∞) (hb : Tendsto b l (𝓝 (F x₀)))
    (hbound : ∀ n, F (u n) ≤ b n) : Tendsto u l (𝓝 x₀) := by
  apply Filter.tendsto_def.mpr
  intro S hS
  obtain ⟨U, hUS, hU, hxU⟩ := mem_nhds_iff.mp hS
  by_cases hne : (Uᶜ : Set X).Nonempty
  · obtain ⟨y, hy, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne
      hU.isClosed_compl.isCompact (hF.lowerSemicontinuousOn Uᶜ)
    have hgap : F x₀ < F y := by
      apply lt_of_not_ge
      intro hle
      have he := hunique y hle
      exact hy (he ▸ hxU)
    filter_upwards [hb.eventually (gt_mem_nhds hgap)] with n hn
    apply hUS
    by_contra hnot
    exact (not_lt_of_ge ((hmin hnot).trans (hbound n))) hn
  · exact Eventually.of_forall fun n => hUS (by
      by_contra hnot
      exact hne ⟨u n, hnot⟩)


end HarmonicMeasure.Potential

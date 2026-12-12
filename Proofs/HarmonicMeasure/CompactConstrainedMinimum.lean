module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section


/-!
Convergence of asymptotic minimisers with moving constraints. The compact-neighbourhood argument of `CompactMinimumConvergence` applies when the measures eventually meet each fixed member of a nested family of closed constraints.
-/
noncomputable section
open Filter Set
open scoped ENNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem tendsto_of_compact_constrained_unique_minimum
    {ι X : Type*} {l : Filter ι} [TopologicalSpace X] [CompactSpace X]
    (F : X → ENNReal) (hF : LowerSemicontinuous F) (x₀ : X)
    (A : ℕ → Set X) (hA : ∀ j,IsClosed (A j)) (hmono : Antitone A)
    (hx₀ : ∀ j,x₀∈A j)
    (hunique : ∀ x,(∀ j,x∈A j) → F x ≤ F x₀ → x=x₀)
    (u : ι → X) (hcarrier : ∀ j,∀ᶠ n in l,u n∈A j)
    (b : ι → ENNReal) (hb : Tendsto b l (𝓝 (F x₀)))
    (hbound : ∀ᶠ n in l,F (u n) ≤ b n) : Tendsto u l (𝓝 x₀) := by
  apply Filter.tendsto_def.mpr
  intro S hS
  obtain ⟨U,hUS,hU,hxU⟩ := mem_nhds_iff.mp hS
  let C := fun j => A j∩{x | x∉U ∧ F x ≤ F x₀}
  have hClosed (j : ℕ) : IsClosed (C j) :=
    (hA j).inter (hU.isClosed_compl.inter (hF.isClosed_preimage (F x₀)))
  have hDecrease (j : ℕ) : C (j+1)⊆C j := by
    intro x hx
    exact ⟨hmono (by omega) hx.1,hx.2⟩
  have hempty : ∃ j,C j=∅ := by
    by_contra hn
    have hnonempty (j : ℕ) : (C j).Nonempty := Set.nonempty_iff_ne_empty.mpr (fun he => hn ⟨j,he⟩)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hDecrease hnonempty (hClosed 0).isCompact hClosed
    have hAll (j : ℕ) : x∈A j := (mem_iInter.mp hx j).1
    have hxF : F x ≤ F x₀ := (mem_iInter.mp hx 0).2.2
    have he := hunique x hAll hxF
    exact (mem_iInter.mp hx 0).2.1 (he ▸ hxU)
  obtain ⟨j,hj⟩ := hempty
  by_cases hne : (A j∩Uᶜ).Nonempty
  · obtain ⟨y,hy,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne
      ((hA j).inter hU.isClosed_compl).isCompact (hF.lowerSemicontinuousOn (A j∩Uᶜ))
    have hgap : F x₀ < F y := by
      apply lt_of_not_ge
      intro hle
      have hyC : y∈C j := ⟨hy.1,hy.2,hle⟩
      rw [hj] at hyC
      exact hyC
    filter_upwards [hcarrier j,hb.eventually (gt_mem_nhds hgap),hbound] with n hn hbn hFn
    apply hUS
    by_contra hnot
    exact (not_lt_of_ge ((hmin ⟨hn,hnot⟩).trans hFn)) hbn
  · filter_upwards [hcarrier j] with n hn
    apply hUS
    by_contra hnot
    exact hne ⟨u n,hn,hnot⟩

end HarmonicMeasure.Potential

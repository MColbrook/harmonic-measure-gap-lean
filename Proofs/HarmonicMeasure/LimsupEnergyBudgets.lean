module

public import HarmonicMeasure.CompactConstrainedMinimum
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section


/-! Actual tail-supremum budgets are constructed from an energy limsup.
Together with compact constrained-minimum convergence, this avoids assuming
a separate convergence budget or an unproved subsequence conclusion. -/
noncomputable section
open Filter Set Function
open scoped ENNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem exists_energy_budgets_of_limsup_le (f : ℕ → ENNReal) (E : ENNReal)
    (h : limsup f atTop ≤ E) :
    ∃ b : ℕ → ENNReal,Tendsto b atTop (𝓝 E) ∧ ∀ n,f n ≤ b n := by
  let t := fun n => ⨆ m≥n,f m
  have ht : Antitone t := by
    intro n k hnk
    apply iSup_le
    intro m
    apply iSup_le
    intro hkm
    exact le_iSup_of_le m (le_iSup_of_le (hnk.trans hkm) le_rfl)
  have hlim : Tendsto t atTop (𝓝 (limsup f atTop)) := by
    simpa only [limsup_eq_iInf_iSup_of_nat,t] using tendsto_atTop_iInf ht
  refine ⟨fun n => max E (t n),?_,?_⟩
  · have hc : Tendsto (fun _ : ℕ => E) atTop (𝓝 E) := tendsto_const_nhds
    simpa only [max_eq_left h] using hc.max hlim
  · intro n
    have hself : f n ≤ t n := by
      dsimp only [t]
      exact le_iSup_of_le n (le_iSup_of_le (show n ≤ n from le_rfl) (le_rfl : f n ≤ f n))
    exact hself.trans (le_max_right E (t n))

 theorem tendsto_of_compact_constrained_energy_limsup
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → ENNReal) (hF : LowerSemicontinuous F) (x₀ : X)
    (A : ℕ → Set X) (hA : ∀ j,IsClosed (A j)) (hmono : Antitone A)
    (hx₀ : ∀ j,x₀∈A j)
    (hunique : ∀ x,(∀ j,x∈A j) → F x ≤ F x₀ → x=x₀)
    (u : ℕ → X) (hcarrier : ∀ j,∀ᶠ n in atTop,u n∈A j)
    (henergy : limsup (fun n => F (u n)) atTop ≤ F x₀) :
    Tendsto u atTop (𝓝 x₀) := by
  obtain ⟨b,hb,hbound⟩ := exists_energy_budgets_of_limsup_le _ _ henergy
  exact tendsto_of_compact_constrained_unique_minimum F hF x₀ A hA hmono hx₀ hunique
    u hcarrier b hb (Eventually.of_forall hbound)

end HarmonicMeasure.Potential

module

public import PalomarAnalyticStatementBridges

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Filter
open scoped Topology
namespace PalomarHarmonic

theorem ereal_limsup_le_zero_of_eventual_upper
    (f : ℝ → ℝ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), f ρ ≤ δ) :
    limsup (fun ρ : ℝ => (f ρ : EReal)) (𝓝[>] (0 : ℝ)) ≤ 0 := by
  apply (Filter.limsup_le_iff').2
  intro y hy
  obtain ⟨δ, hδ, hδy⟩ := EReal.exists_between_coe_real hy
  have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ
  filter_upwards [h δ hδr] with ρ hρ
  exact (EReal.coe_le_coe_iff.mpr hρ).trans hδy.le

end PalomarHarmonic

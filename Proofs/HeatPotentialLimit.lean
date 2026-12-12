module

public import HeatPotential

@[expose] public section


/-! Full positive-time convergence, including the infinite-potential case.
The already proved increasing sequence of tails is cofinal at zero, and
antitonicity supplies the complete right-hand limit. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem regularizedPotential_tendsto_zero (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (x : Ambient d) :
    Tendsto (fun τ : ℝ => regularizedPotential d μ τ x) (𝓝[>] (0 : ℝ))
      (𝓝 (newtonianPotential d μ x)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((regularizedPotential_tendsto d hd μ x).eventually (lt_mem_nhds ha))
    have hpos : (0 : ℝ)<1/((N : ℝ)+1) := by positivity
    have hevent : ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),τ<1/((N : ℝ)+1) :=
      (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds
    filter_upwards [hevent] with τ hτ
    exact (hN N le_rfl).trans_le ((regularizedPotential_antitone d μ x) hτ.le)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (regularizedPotential_le d hd μ hτ.le x).trans_lt ha

end HarmonicMeasure.Heat

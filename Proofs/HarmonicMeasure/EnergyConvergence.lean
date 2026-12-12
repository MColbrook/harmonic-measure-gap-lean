module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! Actual energy convergence follows from weak convergence, genuine lower
semicontinuity and the proved sharp upper limsup. No lower-energy convergence
or subsequence claim is assumed. The extended-real infinite case is retained. -/
noncomputable section
open Filter Set Function
open scoped ENNReal Topology Classical
namespace HarmonicMeasure.Potential

 theorem energy_tendsto_of_lowerSemicontinuous_of_limsup
    {X : Type*} [TopologicalSpace X] (F : X → ENNReal) (hF : LowerSemicontinuous F)
    (u : ℕ → X) (x₀ : X) (hu : Tendsto u atTop (𝓝 x₀))
    (henergy : limsup (fun n => F (u n)) atTop ≤ F x₀) :
    Tendsto (fun n => F (u n)) atTop (𝓝 (F x₀)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact hu.eventually ((hF.isOpen_preimage a).mem_nhds ha)
  · intro b hb
    exact eventually_lt_of_limsup_lt (henergy.trans_lt hb)

end HarmonicMeasure.Potential

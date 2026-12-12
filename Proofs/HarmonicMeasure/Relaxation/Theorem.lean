module

public import HarmonicMeasure.Relaxation.Cubic

@[expose] public section


noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

/-- Full displayed scalar statement of Theorem 6.3 for the actual optimization
over the admissible class of Proposition 5.1. No realization by equilibrium
potentials or harmonic measures is asserted by this scalar theorem. -/
theorem full_scalar_relaxation :
    (∀ m : ℕ, 2 ≤ m → Obstruction.lowerBound m ≤ value m) ∧
    Tendsto value atTop (𝓝 (Real.exp (-2))) ∧
    ((1 : ℝ)/13 ≤ value 2 ∧ value 2 < 4/49) :=
  ⟨fun _ hm => lowerBound_le_value hm, value_tendsto, dimension_three_interval⟩


end HarmonicMeasure.Relaxation

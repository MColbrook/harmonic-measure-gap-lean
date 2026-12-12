module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic

@[expose] public section


/-! The literal finite witness/mesh conditions in manuscript Section7.
Every field is a mass, radius or mesh inequality. There is no entropy,
conditional Brownian comparison or dimension assertion in this record. -/
namespace HarmonicMeasure.WitnessEntropy

structure MeshWitnessConditions {I : Type*}
    (p w mesh scale : I → ℝ) (fine : Finset I) (s C N T coarse bandwidth : ℝ) : Prop where
  nonnegative : ∀i,0 ≤ w i
  dominated : ∀i,w i ≤ p i
  mesh_positive : ∀i,0 < mesh i
  mesh_le_one : ∀i,mesh i ≤ 1
  coarse_nonnegative : 0 ≤ coarse
  fine_scale_positive : ∀i∈fine,0 < scale i
  fine_mass : ∀i∈fine,w i ≤ C*(scale i)^s
  bandwidth_control : ∀i∈fine,-Real.log (mesh i)-bandwidth ≤ -Real.log (scale i)
  fine_log_lower : ∀i∈fine,N ≤ -Real.log (mesh i)
  fine_log_upper : ∀i∈fine,-Real.log (mesh i) ≤ T
  coarse_log_upper : ∀i∉fine,-Real.log (mesh i) ≤ coarse
  coarse_witness_zero : ∀i∉fine,w i=0

end HarmonicMeasure.WitnessEntropy

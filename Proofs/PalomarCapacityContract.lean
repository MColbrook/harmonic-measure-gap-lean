module

public import PalomarBrownianContract

@[expose] public section

set_option backward.proofsInPublic true


noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic
def coefficient (d : ℕ) : ENNReal :=
  ((((d-2 : ℕ) : ENNReal)*(d : ENNReal)*volume (ball (0 : E d) 1)))⁻¹
def rieszKernel {X : Type*} [MetricSpace X] (q : ℕ) (x y : X) : ENNReal :=
  (edist x y^q)⁻¹
def weightedEnergy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (c : ENNReal) (q : ℕ) (μ : Measure X) : ENNReal :=
  ∫⁻ z : X×X,c*rieszKernel q z.1 z.2 ∂(μ.prod μ)
def capacity (d : ℕ) (K : Set (E d)) : ENNReal :=
  (⨅ π : ProbabilityMeasure K,weightedEnergy (coefficient d) (d-2) (π : Measure K))⁻¹
def energy (d : ℕ) (μ : Measure (E d)) : ENNReal := weightedEnergy (coefficient d) (d-2) μ
def EquilibriumData (d : ℕ) (K : Set (E d)) :=
  {π : ProbabilityMeasure K //
    weightedEnergy (coefficient d) (d-2) (π : Measure K)=(capacity d K)⁻¹ ∧
    ∀ ν : ProbabilityMeasure K,weightedEnergy (coefficient d) (d-2) (π : Measure K)≤
      weightedEnergy (coefficient d) (d-2) (ν : Measure K)}

end PalomarHarmonic

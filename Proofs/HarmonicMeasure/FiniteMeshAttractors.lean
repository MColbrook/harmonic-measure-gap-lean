module

public import HarmonicMeasure.FiniteMeshEnergy
public import HarmonicMeasure.BernoulliNewtonian
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


/-! Literal attractors and literal Bernoulli probabilities of the actual
finite mesh systems. Their compact ambient carrier, shrinking distance to
the source and nonpolarity are proved from the displayed affine maps. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation.FiniteMeshAssignment
section Geometry
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable {E D : Set X} {k : NNReal} (Q : FiniteMeshAssignment E D k)
  (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (L : NNReal) (hL : (4 : NNReal) ≤ L)

theorem attractor_subset_halfBall :
    (Q.system hk hz L hL).attractor⊆Metric.ball 0 (1/2 : ℝ) :=
  meshAffineSystem_attractor_halfBall Q.centre Q.mesh Q.mesh_ne_zero
    (fun i => (Q.mesh_le i).trans hk) (fun i => hz _ (Q.centre_mem i)) Q.separated L hL

theorem attractor_subset_cthickening :
    (Q.system hk hz L hL).attractor⊆Metric.cthickening (k : ℝ) E := by
  let S := Q.system hk hz L hL
  intro x hx
  rw [S.attractor_invariant] at hx
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hx
  have hcar : u∈Metric.closedBall (0 : X) (1/2 : ℝ) := by
    obtain ⟨a,rfl⟩ := hu
    exact S.coding_mem_carrier a
  have hb := affineDilation_ball_bound (Q.centre i) (meshRatio Q.mesh L i)
    (meshRatio_ne_zero Q.mesh Q.mesh_ne_zero L hL i) hcar
  change dist (S.maps i u) (Q.centre i) ≤ (meshRatio Q.mesh L i : ℝ)/2 at hb
  apply mem_cthickening_of_dist_le _ (Q.centre i) (k : ℝ) E (Q.centre_mem i)
  have hr : (meshRatio Q.mesh L i : ℝ) ≤ k := by
    exact_mod_cast (meshRatio_le_mesh Q.mesh L hL i).trans (Q.mesh_le i)
  exact hb.trans (by nlinarith only [hr,k.property])

def bernoulliProbability (μ : Measure X) [IsFiniteMeasure μ] (hmass : μ D≠0) :
    ProbabilityMeasure X :=
  ⟨(Q.system hk hz L hL).codedMeasure
    (bernoulliSequence (Q.probability μ hmass : Measure (Fin Q.card))),inferInstance⟩

theorem bernoulliProbability_carried (μ : Measure X) [IsFiniteMeasure μ] (hmass : μ D≠0) :
    (Q.bernoulliProbability hk hz L hL μ hmass : Measure X)
      (Q.system hk hz L hL).attractorᶜ=0 :=
  (Q.system hk hz L hL).codedMeasure_carried_by_attractor _
end Geometry

section Newtonian
variable {d : ℕ} [Fact (3 ≤ d)]
local instance : Nonempty (Fin d) := ⟨⟨0,by have hd : 3 ≤ d := Fact.out;omega⟩⟩
variable {E D : Set (Euclidean d)} {k : NNReal} (Q : FiniteMeshAssignment E D k)
  (hk : k ≤ 1) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (L : NNReal) (hL : (4 : NNReal) ≤ L)

theorem newtonianCapacity_ne_zero (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hmass : μ D≠0)
    (hΓ : (Q.system hk hz L hL).bernoulliEnergyRatio (d-2)
      (Q.probability μ hmass : Measure (Fin Q.card)) < 1) :
    newtonianCapacityOn d (Q.system hk hz L hL).attractor≠0 :=
  (Q.system hk hz L hL).bernoulli_newtonianCapacity_ne_zero (Q.probability μ hmass) hΓ
end Newtonian
end HarmonicMeasure.Approximation.FiniteMeshAssignment

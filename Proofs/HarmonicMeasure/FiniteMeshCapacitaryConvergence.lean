module

public import HarmonicMeasure.FiniteMeshAttractors
public import HarmonicMeasure.NewtonianRieszLimit
public import HarmonicMeasure.MovingCompactCapacity

@[expose] public section


/-! Actual affine self-similar compact sets satisfy the moving-carrier
capacity/equilibrium convergence theorem. Their compact carrier, distance
to E, probability support and nonpolarity are derived from the actual maps.
The energy hypothesis is the literal quantity proved by FiniteMeshEnergy;
no capacity or weak-convergence conclusion is an input. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

set_option backward.isDefEq.respectTransparency false in
theorem finite_mesh_capacitary_convergence (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (D : ℕ → Set (Euclidean d)) (k : ℕ → NNReal) (hk : ∀ n,k n ≤ 1)
    (Q : ∀ n,FiniteMeshAssignment E (D n) (k n))
    (hmass : ∀ n,(canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) (D n)≠0)
    (hkzero : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 0))
    (L : ℕ → NNReal) (hL : ∀ n,(4 : NNReal) ≤ L n)
    (hΓ : ∀ n,((Q n).system (hk n) hz (L n) (hL n)).bernoulliEnergyRatio (d-2)
      ((Q n).probability (canonicalEquilibriumProbability d hd E hE hcapE) (hmass n) :
        Measure (Fin (Q n).card)) < 1)
    (hRiesz : limsup (fun n => rieszEnergy (d-2)
      ((Q n).bernoulliProbability (hk n) hz (L n) (hL n)
        (canonicalEquilibriumProbability d hd E hE hcapE) (hmass n) : Measure (Euclidean d))) atTop ≤
      rieszEnergy (d-2) (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d))) :
    let K := fun n => ((Q n).system (hk n) hz (L n) (hL n)).attractor
    ∃ hcap : ∀ n,newtonianCapacityOn d (K n)≠0,
      Tendsto (fun n => newtonianCapacityOn d (K n)) atTop (𝓝 (newtonianCapacityOn d E)) ∧
      Tendsto (fun n => canonicalEquilibriumProbability d hd (K n)
        (((Q n).system (hk n) hz (L n) (hL n)).attractor_compact) (hcap n)) atTop
        (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
      Tendsto (fun n => canonicalCapacitaryFiniteMeasure d hd (K n)
        (((Q n).system (hk n) hz (L n) (hL n)).attractor_compact)) atTop
        (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) := by
  letI : Fact (3 ≤ d) := ⟨hd⟩
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let μ := canonicalEquilibriumProbability d hd E hE hcapE
  let S := fun n => (Q n).system (hk n) hz (L n) (hL n)
  let K := fun n => (S n).attractor
  let β := fun n => (Q n).bernoulliProbability (hk n) hz (L n) (hL n) μ (hmass n)
  have hK (n : ℕ) : IsCompact (K n) := (S n).attractor_compact
  have hcap (n : ℕ) : newtonianCapacityOn d (K n)≠0 :=
    (Q n).newtonianCapacity_ne_zero (hk n) hz (L n) (hL n) μ (hmass n) (hΓ n)
  have hKB (n : ℕ) : K n⊆Metric.closedBall 0 (1/2 : ℝ) :=
    ((Q n).attractor_subset_halfBall (hk n) hz (L n) (hL n)).trans Metric.ball_subset_closedBall
  have hEB : E⊆Metric.closedBall 0 (1/2 : ℝ) := by
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [hz x hx]
  have hclose : ∀ᶠ n in atTop,K n⊆Metric.cthickening (k n : ℝ) E :=
    Eventually.of_forall (fun n => (Q n).attractor_subset_cthickening (hk n) hz (L n) (hL n))
  have hβK (n : ℕ) : (β n : Measure (Euclidean d)) (K n)ᶜ=0 :=
    (Q n).bernoulliProbability_carried (hk n) hz (L n) (hL n) μ (hmass n)
  have hβI : limsup (fun n => newtonianEnergy d (β n : Measure (Euclidean d))) atTop ≤
      (newtonianCapacityOn d E)⁻¹ := by
    have h := newtonianEnergy_limsup_le_of_rieszEnergy_limsup d hd
      (fun n => (β n : Measure (Euclidean d))) μ hRiesz
    simpa only [μ,canonicalEquilibriumProbability_energy] using h
  exact ⟨hcap,capacities_equilibrium_and_charges_tendsto_of_energy_witnesses
    d hd (Metric.closedBall 0 (1/2 : ℝ)) E (isCompact_closedBall _ _) hE hcapE hEB
    K hK hcap hKB (fun n => (k n : ℝ)) hkzero hclose β hβK hβI⟩

end HarmonicMeasure.Approximation

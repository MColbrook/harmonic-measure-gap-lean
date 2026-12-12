module

public import HarmonicMeasure.PhysicalNearestAssignment
public import HarmonicMeasure.MeshEnergyApproximation

@[expose] public section


/-! Actual energy approximation from genuine finite mesh assignments.
All geometric and partition inputs are the proved fields constructed by
physicalNearestAssignment. Slow scales, actual Gamma decay, finite target
energy and the sharp energy limsup are conclusions, not input fields. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

namespace FiniteMeshAssignment
variable {E D : Set X} {k : NNReal}

 def system (Q : FiniteMeshAssignment E D k) (hk : k ≤ 1)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (L : NNReal) (hL : (4 : NNReal) ≤ L) :
    HarmonicMeasure.SelfSimilar.SimilaritySystem (Fin Q.card) X :=
  meshAffineSystem Q.centre Q.mesh Q.mesh_ne_zero (fun i => (Q.mesh_le i).trans hk)
    (fun i => hz _ (Q.centre_mem i)) Q.separated L hL

 def probability (Q : FiniteMeshAssignment E D k) (μ : Measure X) [IsFiniteMeasure μ]
    (hmass : μ D≠0) : ProbabilityMeasure (Fin Q.card) :=
  cellProbability μ Q.cell Q.measurable_cell Q.disjoint_cell
    (by rw [Q.union_cell];exact hmass)

 theorem probability_singleton (Q : FiniteMeshAssignment E D k) (μ : Measure X) [IsFiniteMeasure μ]
    (hmass : μ D≠0) (i : Fin Q.card) :
    (Q.probability μ hmass : Measure (Fin Q.card)) {i}=μ (Q.cell i)/μ D := by
  rw [probability,cellProbability_singleton,Q.union_cell]
end FiniteMeshAssignment

set_option backward.isDefEq.respectTransparency false in
 theorem exists_finite_mesh_energy_approximation (μ : Measure X) [IsFiniteMeasure μ]
    (q : ℕ) (hq : 0 < q) (hE : rieszEnergy q μ≠∞)
    (E : Set X) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (D : ℕ → Set X) (hDE : ∀ n,D n⊆E)
    (k : ℕ → NNReal) (hk : ∀ n,k n ≤ 1)
    (Q : ∀ n,FiniteMeshAssignment E (D n) (k n))
    (hmass : ∀ n,μ (D n)≠0)
    (hmasslimit : Tendsto (fun n => μ (D n)) atTop (𝓝 1))
    (hkzero : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 0))
    (w : ℕ → ℝ) (hw : Tendsto w atTop atTop) :
    ∃ L : ℕ → NNReal,∃ hL : ∀ n,(4 : NNReal) ≤ L n,
      Monotone L ∧ Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ENNReal)^q*localRieszEnergy q μ (k n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n : ℝ)^q) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) ∧
      (let S := fun n => (Q n).system (hk n) hz (L n) (hL n)
       let p := fun n => (Q n).probability μ (hmass n)
       let β := fun n => (S n).codedMeasure (bernoulliSequence (p n : Measure (Fin (Q n).card)))
       Tendsto (fun n => (S n).bernoulliEnergyRatio q (p n : Measure (Fin (Q n).card))) atTop (𝓝 0) ∧
       limsup (fun n => (S n).bernoulliCrossEnergy q (p n : Measure (Fin (Q n).card))) atTop ≤ rieszEnergy q μ ∧
       (∀ᶠ n in atTop,rieszEnergy q (β n)≠∞) ∧
       limsup (fun n => rieszEnergy q (β n)) atTop ≤ rieszEnergy q μ) := by
  have hmC (n : ℕ) : μ (⋃ i,(Q n).cell i)≠0 := by rw [(Q n).union_cell];exact hmass n
  have hmLimit : Tendsto (fun n => μ (⋃ i,(Q n).cell i)) atTop (𝓝 1) := by
    simpa only [FiniteMeshAssignment.union_cell] using hmasslimit
  have hR (n : ℕ) (i j : Fin (Q n).card) (_hij : i≠j)
      (x : X) (hx : x∈(Q n).cell i) (y : X) (hy : y∈(Q n).cell j) : dist x y ≤ (1 : ℝ) := by
    have hxD : x∈D n := by rw [←(Q n).union_cell];exact mem_iUnion.mpr ⟨i,hx⟩
    have hyD : y∈D n := by rw [←(Q n).union_cell];exact mem_iUnion.mpr ⟨j,hy⟩
    have htri := dist_triangle x 0 y
    rw [dist_zero_right,dist_zero_left] at htri
    linarith [hz x (hDE n hxD),hz y (hDE n hyD)]
  have h := exists_mesh_bernoulli_energy_approximation μ q hq hE
    (fun n => (Q n).card) (fun n => (Q n).cell)
    (fun n => (Q n).measurable_cell) (fun n => (Q n).disjoint_cell) hmC
    (fun n => (Q n).centre) (fun n => (Q n).mesh) (fun n => (Q n).mesh_ne_zero)
    (fun n i => ((Q n).mesh_le i).trans (hk n))
    (fun n i => hz _ ((Q n).centre_mem i)) (fun n => (Q n).separated)
    (fun n => (k n : ℝ)) w (fun n i => by exact_mod_cast (Q n).mesh_le i)
    (fun n i x hx => (Q n).cell_subset_ball i hx) 1 hR hkzero hw hmLimit
  simpa only [FiniteMeshAssignment.system,FiniteMeshAssignment.probability] using h

end HarmonicMeasure.Approximation

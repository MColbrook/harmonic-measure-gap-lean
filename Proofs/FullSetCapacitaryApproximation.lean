module

public import FullSetMeshAssignment
public import HarmonicMeasure.FiniteMeshEnergyConvergence
public import HarmonicMeasure.CoarseScales

@[expose] public section


/-!
Single-scale capacitary approximation in the case α ≤ d − 2. Partitioning the entire set retains mass one. Enlarging the finite mesh gives convergence of energies, capacities and equilibrium measures.
-/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Metric Filter
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped NNReal ENNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

def fullSetMeshSequence (d : ℕ) (E : Set (Euclidean d)) (hE : IsCompact E)
    (n : ℕ) : FiniteMeshAssignment E E (coarseMesh n) :=
  fullSetUniformMeshAssignment E hE (coarseMesh n) (coarseMesh_ne_zero n)

set_option backward.isDefEq.respectTransparency false in
theorem exists_full_set_uniform_mesh_capacitary_approximation
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hE : IsCompact E)
    (hcapE : newtonianCapacityOn d E ≠ 0)
    (hz : ∀ x∈E, ‖x‖ ≤ (1/4 : ℝ)) :
    ∃ L : ℕ → NNReal, ∃ hL : ∀ n, (4 : NNReal) ≤ L n,
      Monotone L ∧ Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ENNReal)^(d-2) * localRieszEnergy (d-2)
        (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d))
        (coarseMesh n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ)/(L n : ℝ)^(d-2)) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) ∧
      ∃ n1 : ℕ,
      let K := fun j => ((fullSetMeshSequence d E hE (j+n1)).system (coarseMesh_le_one (j+n1)) hz
        (L (j+n1)) (hL (j+n1))).attractor
      ∃ hcap : ∀ j, newtonianCapacityOn d (K j) ≠ 0,
        Tendsto (fun j => newtonianCapacityOn d (K j)) atTop
          (𝓝 (newtonianCapacityOn d E)) ∧
        Tendsto (fun j => canonicalEquilibriumProbability d hd (K j)
          (((fullSetMeshSequence d E hE (j+n1)).system (coarseMesh_le_one (j+n1)) hz
            (L (j+n1)) (hL (j+n1))).attractor_compact) (hcap j)) atTop
          (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
        Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j)
          (((fullSetMeshSequence d E hE (j+n1)).system (coarseMesh_le_one (j+n1)) hz
            (L (j+n1)) (hL (j+n1))).attractor_compact)) atTop
          (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hmassE : (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) E = 1 :=
    (prob_compl_eq_zero_iff hE.isClosed.measurableSet).mp
      (canonicalEquilibriumProbability_carried d hd E hE hcapE)
  have hmass : ∀ n : ℕ,
      (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) E ≠ 0 := by
    intro n
    rw [hmassE]
    exact one_ne_zero
  have hmasslimit : Tendsto (fun _ : ℕ =>
      (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) E)
      atTop (𝓝 1) := by simpa only [hmassE] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ENNReal)) atTop (𝓝 1))
  simpa only using (exists_finite_mesh_capacitary_approximation d hd E hE hcapE hz
    (fun _ => E) (fun _ => Subset.rfl) coarseMesh coarseMesh_le_one
    (fullSetMeshSequence d E hE)
    hmass hmasslimit coarseMesh_tendsto_zero (fun n => (n : ℝ))
    tendsto_natCast_atTop_atTop)

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.FiniteMeshEnergyConvergence
public import HarmonicMeasure.CertifiedPhysicalAssignments

@[expose] public section


/-! A transparent statement of the complete proved finite-mesh conclusion,
then its actual instantiation by the certified physical nearest assignments.
All desired capacity/weak limits are constructed conclusions. Delta still has
explicit vanishing/coarse-separation hypotheses; Brownian oscillation is not
claimed here. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace HarmonicMeasure.Approximation

def HasFiniteMeshCapacitaryApproximation (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (D : ℕ → Set (Euclidean d)) (k : ℕ → NNReal) (hk : ∀ n,k n ≤ 1)
    (Q : ∀ n,FiniteMeshAssignment E (D n) (k n)) (w : ℕ → ℝ) : Prop :=
    ∃ L : ℕ → NNReal,∃ hL : ∀ n,(4 : NNReal) ≤ L n,
      Monotone L ∧ Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (L n : ENNReal)^(d-2)*localRieszEnergy (d-2)
        (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) (k n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => w n/(L n : ℝ)^(d-2)) atTop atTop ∧
      Tendsto (fun n => Real.log (L n : ℝ)/(n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (Real.log (L n : ℝ)/Real.log 2)/(n : ℝ)) atTop (𝓝 0) ∧
      ∃ n1 : ℕ,
      let K := fun j => ((Q (j+n1)).system (hk (j+n1)) hz (L (j+n1)) (hL (j+n1))).attractor
      ∃ hcap : ∀ j,newtonianCapacityOn d (K j)≠0,
        Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E)) ∧
        Tendsto (fun j => canonicalEquilibriumProbability d hd (K j)
          (((Q (j+n1)).system (hk (j+n1)) hz (L (j+n1)) (hL (j+n1))).attractor_compact) (hcap j)) atTop
          (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
        Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j)
          (((Q (j+n1)).system (hk (j+n1)) hz (L (j+n1)) (hL (j+n1))).attractor_compact)) atTop
          (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE))

set_option backward.isDefEq.respectTransparency false in
theorem CertifiedApproximationSequence.exists_actual_capacitary_approximation
    {d C0 : ℕ} [NeZero d] (hd : 3 ≤ d)
    (E F : Set (Euclidean d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFE : F⊆E)
    (hFmass : (canonicalEquilibriumProbability d hd E hE hcapE : Measure (Euclidean d)) F≠0)
    (c η : ℝ) (hc : 0 < c) (G : ℕ → Set (Euclidean d)) (hGF : ∀ n,G n⊆F)
    (hC0 : 1 ≤ C0)
    (C : CertifiedApproximationSequence d
      (ProbabilityTheory.cond (canonicalEquilibriumProbability d hd E hE hcapE) F) E F c G C0 η)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ᶠ j in atTop,4*(coarseMesh (j+C.shift) : ℝ) ≤ δ j) :
    ∃ j0 : ℕ,
      ∃ hATail : ∀ j,5 ≤ (2 : ℝ)^(bufferWeight c C.bands ((j+j0)+C.shift)/capacityWeightBound d),
      ∃ hδTail : ∀ j,4*(coarseMesh ((j+j0)+C.shift) : ℝ) ≤ δ (j+j0),
      let Q := fun j => C.physicalAssignment hd hE hF.isClosed.measurableSet hFE hGF hC0
        (j+j0) (hATail j) (δ (j+j0)) (hδTail j)
      HasFiniteMeshCapacitaryApproximation d hd E hE hcapE hz
        (fun j => bufferTrim C.bands F (C.stage (j+j0)).inner (C.stage (j+j0)).outer∪
          coarseAvailable E F (δ (j+j0)))
        (fun j => coarseMesh ((j+j0)+C.shift))
        (fun j => coarseMesh_le_one ((j+j0)+C.shift)) Q
        (fun j => bufferWeight c C.bands ((j+j0)+C.shift)) := by
  let μ := canonicalEquilibriumProbability d hd E hE hcapE
  have hEfull : (μ : Measure (Euclidean d)) Eᶜ=0 :=
    canonicalEquilibriumProbability_carried d hd E hE hcapE
  obtain ⟨j0,hATail,hδTail,hhalf,hmasslim⟩ :=
    C.exists_original_assignment_tail (μ : Measure (Euclidean d)) hd hc hE hEfull hF hFE hFmass
      hGF hC0 δ hδzero hδ
  let Q := fun j => C.physicalAssignment hd hE hF.isClosed.measurableSet hFE hGF hC0
    (j+j0) (hATail j) (δ (j+j0)) (hδTail j)
  let D := fun j => bufferTrim C.bands F (C.stage (j+j0)).inner (C.stage (j+j0)).outer∪
    coarseAvailable E F (δ (j+j0))
  have hDE (j : ℕ) : D j⊆E := by
    intro x hx
    rcases hx with hx | hx
    · exact hFE hx.1.1
    · exact hx.1
  have hmass (j : ℕ) : (μ : Measure (Euclidean d)) (D j)≠0 := by
    have hb : (1/2 : ENNReal) ≤ (μ : Measure (Euclidean d)) (D j) := by
      simpa only [FiniteMeshAssignment.union_cell] using hhalf j
    exact (lt_of_lt_of_le (by norm_num : (0 : ENNReal) < 1/2) hb).ne'
  have hm : Tendsto (fun j => (μ : Measure (Euclidean d)) (D j)) atTop (𝓝 1) := by
    simpa only [FiniteMeshAssignment.union_cell] using hmasslim
  have hk : Tendsto (fun j => (coarseMesh ((j+j0)+C.shift) : ℝ)) atTop (𝓝 0) :=
    (coarseMesh_tendsto_zero.comp (tendsto_add_atTop_nat C.shift)).comp (tendsto_add_atTop_nat j0)
  have hw : Tendsto (fun j => bufferWeight c C.bands ((j+j0)+C.shift)) atTop atTop :=
    ((bufferWeight_tendsto_atTop c hc C.bands C.bands_pos).comp
      (tendsto_add_atTop_nat C.shift)).comp (tendsto_add_atTop_nat j0)
  exact ⟨j0,hATail,hδTail,exists_finite_mesh_capacitary_approximation d hd E hE hcapE hz D hDE
    (fun j => coarseMesh ((j+j0)+C.shift)) (fun j => coarseMesh_le_one _) Q hmass hm hk _ hw⟩

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.SourceCertifiedBuffers
public import HarmonicMeasure.PhysicalAssignmentSequence

@[expose] public section


/-! Every selected-capacity witness survives while the literal physical
fine/coarse nearest assignments are constructed on a genuine tail. The
original source assigns asymptotically full mass, with a positive half-mass
bound at every new stage. Delta's Brownian oscillation property is not
asserted here; its vanishing and coarse-scale separation are explicit. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology ProbabilityTheory Classical
namespace HarmonicMeasure.Approximation.CertifiedApproximationSequence
variable {d C0 : ℕ} {σ : Measure (GridSpace d)} {E F : Set (GridSpace d)}
  {c η : ℝ} {G : ℕ → Set (GridSpace d)}

def physicalAssignment (C : CertifiedApproximationSequence d σ E F c G C0 η)
    (hd : 3 ≤ d) (hE : IsCompact E) (hF : MeasurableSet F) (hFE : F⊆E)
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0) (j : ℕ)
    (hA : 5 ≤ (2 : ℝ)^(bufferWeight c C.bands (j+C.shift)/capacityWeightBound d))
    (δ : ℝ) (hδ : 4*(coarseMesh (j+C.shift) : ℝ) ≤ δ) :
    FiniteMeshAssignment E
      (bufferTrim C.bands F (C.stage j).inner (C.stage j).outer∪coarseAvailable E F δ)
      (coarseMesh (j+C.shift)) :=
  physicalNearestAssignment d σ E F (G (j+C.shift)) hE hF hFE (hGF (j+C.shift))
    C.bands (j+C.shift) (C0*(j+C.shift)) (C.bandwidth (j+C.shift)) (bufferCount (j+C.shift))
    (by simpa only [one_mul] using Nat.mul_le_mul_right (j+C.shift) hC0)
    (C.bandwidth_bound (j+C.shift)).1
    ((2 : ℝ)^(bufferWeight c C.bands (j+C.shift)/capacityWeightBound d)) hA
    (C.stage j).classes (C.stage j).inner (C.stage j).middle (C.stage j).outer
    ((C.stage j).hasBandBuffers hd (C.admissible j).2.2)
    δ (coarseMesh (j+C.shift)) (dyadicRadius_le_coarseMesh (j+C.shift)) hδ

set_option backward.isDefEq.respectTransparency false in
theorem exists_original_assignment_tail
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (C : CertifiedApproximationSequence d (ProbabilityTheory.cond μ F) E F c G C0 η)
    (hd : 3 ≤ d) (hc : 0 < c) (hE : IsCompact E) (hEfull : μ Eᶜ=0)
    (hF : IsCompact F) (hFE : F⊆E) (hFmass : μ F≠0)
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0)
    (δ : ℕ → ℝ) (hδzero : Tendsto δ atTop (𝓝 0))
    (hδ : ∀ᶠ j in atTop,4*(coarseMesh (j+C.shift) : ℝ) ≤ δ j) :
    ∃ j0 : ℕ,
      ∃ hATail : ∀ j,5 ≤ (2 : ℝ)^(bufferWeight c C.bands ((j+j0)+C.shift)/capacityWeightBound d),
      ∃ hδTail : ∀ j,4*(coarseMesh ((j+j0)+C.shift) : ℝ) ≤ δ (j+j0),
      let Q := fun j => C.physicalAssignment hd hE hF.isClosed.measurableSet hFE hGF hC0
        (j+j0) (hATail j) (δ (j+j0)) (hδTail j)
      (∀ j,(1/2 : ENNReal) ≤ μ (⋃ i,(Q j).cell i)) ∧
      Tendsto (fun j => μ (⋃ i,(Q j).cell i)) atTop (𝓝 1) := by
  have hFne : F.Nonempty := by
    by_contra hn
    exact hFmass (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hmass := (C.original_measure_limits hE.isClosed.measurableSet hEfull hF.isClosed hFne hFmass).2
    δ hδzero
  have hhalf := hmass.eventually
    ((lt_mem_nhds (by norm_num : (1/2 : ENNReal) < 1)).mono (fun _ hn => hn.le))
  have hA := (bufferRatio_tendsto_atTop c hc C.bands C.bands_pos (capacityWeightBound d)
    (capacityWeightBound_pos d hd)).comp (tendsto_add_atTop_nat C.shift)
  have hvalid : ∀ᶠ j in atTop,
      5 ≤ (2 : ℝ)^(bufferWeight c C.bands (j+C.shift)/capacityWeightBound d) ∧
      4*(coarseMesh (j+C.shift) : ℝ) ≤ δ j ∧
      (1/2 : ENNReal) ≤ μ (bufferTrim C.bands F (C.stage j).inner (C.stage j).outer∪
        coarseAvailable E F (δ j)) := by
    filter_upwards [hA.eventually (eventually_ge_atTop (5 : ℝ)),hδ,hhalf] with j hAj hδj hm
    exact ⟨hAj,hδj,hm⟩
  obtain ⟨j0,hall⟩ := eventually_atTop.mp hvalid
  have ht (j : ℕ) := hall (j+j0) (by omega : j0 ≤ j+j0)
  refine ⟨j0,(fun j => (ht j).1),(fun j => (ht j).2.1),?_⟩
  dsimp only
  constructor
  · intro j
    simpa only [FiniteMeshAssignment.union_cell] using (ht j).2.2
  · simpa only [FiniteMeshAssignment.union_cell,Function.comp_def] using
      hmass.comp (tendsto_add_atTop_nat j0)

end HarmonicMeasure.Approximation.CertifiedApproximationSequence

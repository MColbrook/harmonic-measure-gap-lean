module

public import HarmonicMeasure.PhysicalNearestAssignment
public import HarmonicMeasure.CoarseScales

@[expose] public section


/-! All eventually valid physical buffer data are assembled on one genuine
cofinal tail. The actual finite nearest assignments then exist at EVERY new
index. No dummy initial similarity system or empty assignment is inserted. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

set_option backward.isDefEq.respectTransparency false in
 theorem exists_physical_assignment_tail (d : ℕ) (σ μ : Measure (GridSpace d))
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hF : MeasurableSet F) (hFE : F⊆E)
    (G : ℕ → Set (GridSpace d)) (hGF : ∀ n,G n⊆F)
    (J C0 : ℕ) (hC0 : 1 ≤ C0) (bw : ℕ → ℕ) (hbw : ∀ n,0 < bw n)
    (A : ℕ → ℝ) (Z U V W : ℕ → Fin J → Set (GridSpace d))
    (hbuffer : ∀ᶠ n in atTop,HasBandBuffers σ J (G n)
      (physicalBandSmallRadius n (C0*n) (bw n)) (physicalBandLargeRadius n (bw n))
      (A n) (bufferCount n) (Z n) (U n) (V n) (W n))
    (hA : Tendsto A atTop atTop) (δ : ℕ → ℝ)
    (hδ : ∀ᶠ n in atTop,4*(coarseMesh n : ℝ) ≤ δ n)
    (hmass : Tendsto (fun n => μ (bufferTrim J F (U n) (W n)∪coarseAvailable E F (δ n))) atTop (𝓝 1)) :
    ∃ n0 : ℕ,
      ∃ hbTail : ∀ j,HasBandBuffers σ J (G (j+n0))
        (physicalBandSmallRadius (j+n0) (C0*(j+n0)) (bw (j+n0)))
        (physicalBandLargeRadius (j+n0) (bw (j+n0)))
        (A (j+n0)) (bufferCount (j+n0)) (Z (j+n0)) (U (j+n0)) (V (j+n0)) (W (j+n0)),
      ∃ hATail : ∀ j,5 ≤ A (j+n0),
      ∃ hδTail : ∀ j,4*(coarseMesh (j+n0) : ℝ) ≤ δ (j+n0),
      let hnM := fun j => (show j+n0 ≤ C0*(j+n0) from by
        simpa only [one_mul] using Nat.mul_le_mul_right (j+n0) hC0)
      let Q := fun j => physicalNearestAssignment d σ E F (G (j+n0)) hE hF hFE (hGF (j+n0))
        J (j+n0) (C0*(j+n0)) (bw (j+n0)) (bufferCount (j+n0)) (hnM j) (hbw (j+n0))
        (A (j+n0)) (hATail j) (Z (j+n0)) (U (j+n0)) (V (j+n0)) (W (j+n0)) (hbTail j)
        (δ (j+n0)) (coarseMesh (j+n0)) (dyadicRadius_le_coarseMesh (j+n0)) (hδTail j)
      (∀ j,(1/2 : ENNReal) ≤ μ (⋃ i,(Q j).cell i)) ∧
      Tendsto (fun j => μ (⋃ i,(Q j).cell i)) atTop (𝓝 1) := by
  have hvalid : ∀ᶠ n in atTop,
      HasBandBuffers σ J (G n) (physicalBandSmallRadius n (C0*n) (bw n))
        (physicalBandLargeRadius n (bw n)) (A n) (bufferCount n) (Z n) (U n) (V n) (W n) ∧
      5 ≤ A n ∧ 4*(coarseMesh n : ℝ) ≤ δ n ∧
        (1/2 : ENNReal) ≤ μ (bufferTrim J F (U n) (W n)∪coarseAvailable E F (δ n)) := by
    have hhalf := hmass.eventually
      ((lt_mem_nhds (by norm_num : (1/2 : ENNReal) < 1)).mono (fun _ hn => hn.le))
    filter_upwards [hbuffer,hA.eventually (eventually_ge_atTop (5 : ℝ)),hδ,hhalf] with n hn hAn hδn hm
    exact ⟨hn,hAn,hδn,hm⟩
  obtain ⟨n0,hall⟩ := eventually_atTop.mp hvalid
  have ht (j : ℕ) := hall (j+n0) (by omega : n0 ≤ j+n0)
  refine ⟨n0,(fun j => (ht j).1),(fun j => (ht j).2.1),(fun j => (ht j).2.2.1),?_⟩
  dsimp only
  constructor
  · intro j
    simpa only [FiniteMeshAssignment.union_cell] using (ht j).2.2.2
  · simpa only [Function.comp_def,FiniteMeshAssignment.union_cell] using
      hmass.comp (tendsto_add_atTop_nat n0)

end HarmonicMeasure.Approximation

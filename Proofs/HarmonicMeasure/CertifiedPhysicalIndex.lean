module

public import HarmonicMeasure.CertifiedPhysicalAssignments
public import HarmonicMeasure.PhysicalIndexIdentity

@[expose] public section


/-! The exact labelled-index identity for the literal certified constructor.
Every original physical centre and mesh is preserved; no tie-order change
or identification with a surrogate finite family is used. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation.CertifiedApproximationSequence

set_option backward.isDefEq.respectTransparency false in
 theorem physicalAssignment_index_identity
    {d C0 : ℕ} {σ : Measure (GridSpace d)} {E F : Set (GridSpace d)}
    {c η : ℝ} {G : ℕ → Set (GridSpace d)}
    (C : CertifiedApproximationSequence d σ E F c G C0 η)
    (hd : 3 ≤ d) (hE : IsCompact E) (hF : MeasurableSet F) (hFE : F⊆E)
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0) (j : ℕ)
    (hA : 5 ≤ (2 : ℝ)^(bufferWeight c C.bands (j+C.shift)/capacityWeightBound d))
    (δ : ℝ) (hδ : 4*(coarseMesh (j+C.shift) : ℝ) ≤ δ) :
    let Q := C.physicalAssignment hd hE hF hFE hGF hC0 j hA δ hδ
    ∃ e : Fin Q.card ≃ ApproximationIndex E F C.bands (C.stage j).middle
      (physicalBandMesh (j+C.shift) (C0*(j+C.shift)) (C.bandwidth (j+C.shift))) δ (coarseMesh (j+C.shift)),
      ∀ a,Q.centre a=approximationCentre E F C.bands (C.stage j).middle
        (physicalBandMesh (j+C.shift) (C0*(j+C.shift)) (C.bandwidth (j+C.shift))) δ (coarseMesh (j+C.shift)) (e a) ∧
        Q.mesh a=approximationMesh E F C.bands (C.stage j).middle
          (physicalBandMesh (j+C.shift) (C0*(j+C.shift)) (C.bandwidth (j+C.shift))) δ (coarseMesh (j+C.shift)) (e a) := by
  intro Q
  simpa only [Q,physicalAssignment] using physicalNearestAssignment_index_identity d σ E F (G (j+C.shift))
    hE hF hFE (hGF (j+C.shift)) C.bands (j+C.shift) (C0*(j+C.shift)) (C.bandwidth (j+C.shift))
    (bufferCount (j+C.shift))
    (by simpa only [one_mul] using Nat.mul_le_mul_right (j+C.shift) hC0)
    (C.bandwidth_bound (j+C.shift)).1
    ((2 : ℝ)^(bufferWeight c C.bands (j+C.shift)/capacityWeightBound d)) hA
    (C.stage j).classes (C.stage j).inner (C.stage j).middle (C.stage j).outer
    ((C.stage j).hasBandBuffers hd (C.admissible j).2.2)
    δ (coarseMesh (j+C.shift)) (dyadicRadius_le_coarseMesh _) hδ

end HarmonicMeasure.Approximation.CertifiedApproximationSequence

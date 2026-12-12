module

public import HarmonicMeasure.CertifiedPhysicalAssignments
public import HarmonicMeasure.MovingCompactCapacity
public import HarmonicMeasure.FiniteMeshAttractors

@[expose] public section


/-! Explicit dependent-index transport for the actual physical constructors.
Only equal indices and equal real delta values are identified; map, carrier
and measure values remain their literal original definitions. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

theorem CertifiedApproximationSequence.physicalAssignment_attractor_congr
    {d C0 : ℕ} [NeZero d] {σ : Measure (GridSpace d)} {E F : Set (GridSpace d)}
    {c η : ℝ} {G : ℕ → Set (GridSpace d)}
    (C : CertifiedApproximationSequence d σ E F c G C0 η)
    (hd : 3 ≤ d) (hE : IsCompact E) (hF : MeasurableSet F) (hFE : F⊆E)
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0) (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ))
    (a b : ℕ) (hab : a=b) (δa δb : ℝ) (hδab : δa=δb)
    (hAa : 5 ≤ (2 : ℝ)^(bufferWeight c C.bands (a+C.shift)/capacityWeightBound d))
    (hAb : 5 ≤ (2 : ℝ)^(bufferWeight c C.bands (b+C.shift)/capacityWeightBound d))
    (hδa : 4*(coarseMesh (a+C.shift) : ℝ) ≤ δa)
    (hδb : 4*(coarseMesh (b+C.shift) : ℝ) ≤ δb)
    (L : NNReal) (hL : (4 : NNReal) ≤ L) :
    ((C.physicalAssignment hd hE hF hFE hGF hC0 a hAa δa hδa).system
      (coarseMesh_le_one _) hz L hL).attractor=
    ((C.physicalAssignment hd hE hF hFE hGF hC0 b hAb δb hδb).system
      (coarseMesh_le_one _) hz L hL).attractor := by
  subst b
  subst δb
  rfl

theorem canonicalEquilibriumProbability_eq_of_set_eq (d : ℕ) (hd : 3 ≤ d)
    (K A : Set (Euclidean d)) (hK : IsCompact K) (hA : IsCompact A)
    (hcapK : newtonianCapacityOn d K≠0) (hcapA : newtonianCapacityOn d A≠0)
    (hEq : K=A) : canonicalEquilibriumProbability d hd K hK hcapK=
      canonicalEquilibriumProbability d hd A hA hcapA := by
  subst A
  rfl

theorem canonicalCapacitaryFiniteMeasure_eq_of_set_eq (d : ℕ) (hd : 3 ≤ d)
    (K A : Set (Euclidean d)) (hK : IsCompact K) (hA : IsCompact A) (hEq : K=A) :
    canonicalCapacitaryFiniteMeasure d hd K hK=canonicalCapacitaryFiniteMeasure d hd A hA := by
  subst A
  rfl

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.PhysicalCapacityCertificate
public import HarmonicMeasure.CountableBallSelection

@[expose] public section


/-! The selected source inner balls have an actual countable Borel
subordinate partition, including the empty-class case. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {d n M bw J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem PhysicalCapacityCertificate.exists_countable_inner_ball_partition
    (C : PhysicalCapacityCertificate d μ E G n M bw J N w) (i : Fin J) :
    ∃ T : Set (C.classes i),T.Countable ∧ ∃ A : T → Set (GridSpace d),
      (∀ z,MeasurableSet (A z)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ z,A z)=C.inner i ∧ ∀ z,A z⊆Metric.ball (z.val : GridSpace d)
        ((C.radii i).radius z.val (C.radii i).triple) := by
  exact exists_countable_open_subordinate_partition
    (fun z : C.classes i => Metric.ball (z : GridSpace d)
      ((C.radii i).radius z (C.radii i).triple)) (fun _ => Metric.isOpen_ball)

end HarmonicMeasure.Approximation

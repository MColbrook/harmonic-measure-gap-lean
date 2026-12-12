module

public import HarmonicMeasure.NormalizedApproximationData

@[expose] public section


/-! Literal source-facing normalized approximation output. The single parent
ball is B(0,1), common to every stage; both manuscript separation at2 and the
prescribed A_j enlargement are included. The final construction theorem proves
Nonempty of this data, rather than assuming any convergence/dimension field. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

structure NormalizedSelfSimilarApproximation
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (A : ℕ → ℝ) (target : ℝ) where
  card : ℕ → ℕ
  system : ∀ j,SelfSimilar.SimilaritySystem (Fin (card j)) (GridSpace d)
  half_ball : ∀ j,(system j).attractor⊆Metric.ball 0 (1/2 : ℝ)
  homotheties : ∀ j i x,(system j).maps i x=(system j).maps i 0+
    (Dilation.ratio ((system j).maps i) : ℝ) • x
  separated_two : ∀ j,Pairwise (fun i k =>
    Disjoint ((system j).maps i '' Metric.closedBall 0 (2 : ℝ))
      ((system j).maps k '' Metric.closedBall 0 (2 : ℝ)))
  into_two : ∀ j i,(system j).maps i '' Metric.closedBall 0 (2 : ℝ)⊆Metric.ball 0 (1 : ℝ)
  separated_prescribed : ∀ j,Pairwise (fun i k =>
    Disjoint ((system j).maps i '' Metric.closedBall 0 (A j))
      ((system j).maps k '' Metric.closedBall 0 (A j)))
  into_prescribed : ∀ j i,(system j).maps i '' Metric.closedBall 0 (A j)⊆Metric.ball 0 (1 : ℝ)
  nonpolar : ∀ j,newtonianCapacityOn d (system j).attractor≠0
  capacity_tendsto : Tendsto (fun j => newtonianCapacityOn d (system j).attractor) atTop
    (𝓝 (newtonianCapacityOn d E))
  probability_tendsto : Tendsto (fun j => canonicalEquilibriumProbability d hd (system j).attractor
    (system j).attractor_compact (nonpolar j)) atTop
      (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE))
  charge_tendsto : Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (system j).attractor
    (system j).attractor_compact) atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE))
  dimension : ℕ → NNReal
  exact_dimension : ∀ j,HarmonicMeasure.IsExactDimensional
    (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
      (nonpolar j) : Measure (GridSpace d)) (dimension j) ∧
      HarmonicMeasure.upperHausdorffDim
        (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
          (nonpolar j) : Measure (GridSpace d))=(dimension j : ENNReal)
  dimension_liminf : target ≤ liminf (fun j => (dimension j : ℝ)) atTop
  dimension_liminf_ennreal : ENNReal.ofReal target ≤ liminf (fun j => (dimension j : ENNReal)) atTop

end HarmonicMeasure.Approximation

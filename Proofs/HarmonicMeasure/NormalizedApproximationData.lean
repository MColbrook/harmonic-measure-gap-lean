module

public import HarmonicMeasure.CertifiedMatchedApproximation
public import HarmonicMeasure.MeasureLocalDimension

@[expose] public section


/-! Explicit constructed output data for the normalized approximation branch.
These are conclusions of the construction theorem, not assumptions replacing
the desired capacity, weak-convergence, exact-dimension or entropy results. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

structure NormalizedDimensionalApproximation
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (s loss : ℝ) where
  card : ℕ → ℕ
  system : ∀ j,SelfSimilar.SimilaritySystem (Fin (card j)) (GridSpace d)
  stage : ℕ → ℕ
  stage_tendsto : Tendsto stage atTop atTop
  L : ℕ → NNReal
  four_le : ∀ j,(4 : NNReal) ≤ L j
  L_monotone : Monotone L
  L_tendsto : Tendsto (fun j => (L j : ℝ)) atTop atTop
  L_slow : Tendsto (fun j => Real.log (L j : ℝ)/(stage j : ℝ)) atTop (𝓝 0)
  half_ball : ∀ j,(system j).attractor⊆Metric.ball 0 (1/2 : ℝ)
  homotheties : ∀ j i x,(system j).maps i x=(system j).maps i 0+
    (Dilation.ratio ((system j).maps i) : ℝ) • x
  near_source : ∀ j,(system j).attractor⊆Metric.cthickening (coarseMesh (stage j) : ℝ) E
  expanded_ball_geometry : ∀ j A,0 ≤ A → 2*A ≤ (L j : ℝ) →
    Pairwise (fun i k => Disjoint ((system j).maps i '' Metric.closedBall 0 A)
      ((system j).maps k '' Metric.closedBall 0 A)) ∧
      ∀ i,(system j).maps i '' Metric.closedBall 0 A⊆Metric.ball 0 (1 : ℝ)
  nonpolar : ∀ j,newtonianCapacityOn d (system j).attractor≠0
  capacity_tendsto : Tendsto (fun j => newtonianCapacityOn d (system j).attractor) atTop
    (𝓝 (newtonianCapacityOn d E))
  probability_tendsto : Tendsto (fun j => canonicalEquilibriumProbability d hd (system j).attractor
    (system j).attractor_compact (nonpolar j)) atTop
      (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE))
  charge_tendsto : Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (system j).attractor
    (system j).attractor_compact) atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE))
  energy_tendsto : Tendsto (fun j => newtonianEnergy d
    (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
      (nonpolar j) : Measure (GridSpace d))) atTop
      (𝓝 (newtonianEnergy d (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))))
  dimension : ℕ → NNReal
  exact_dimension : ∀ j,HarmonicMeasure.IsExactDimensional
    (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
      (nonpolar j) : Measure (GridSpace d)) (dimension j) ∧
      HarmonicMeasure.upperHausdorffDim
        (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
          (nonpolar j) : Measure (GridSpace d))=(dimension j : ENNReal)
  dimension_lower : ∀ ε : ℝ,0 < ε → ∀ᶠ j in atTop,s-loss-ε ≤ (dimension j : ℝ)

end HarmonicMeasure.Approximation

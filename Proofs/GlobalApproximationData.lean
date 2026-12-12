module

public import HarmonicMeasure.NormalizedSelfSimilarApproximation

@[expose] public section


/-! Literal source-facing arbitrary-compact approximation data. One positive
radius is chosen before the whole sequence; every displayed measure, capacity
and exact dimension is that of the actual scaled attractor. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

structure SelfSimilarApproximation (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (A : ℕ → ℝ) (target : ℝ) where
  radius : ℝ
  radius_pos : 0 < radius
  card : ℕ → ℕ
  system : ∀ j, SelfSimilar.SimilaritySystem (Fin (card j)) (GridSpace d)
  half_ball : ∀ j, (system j).attractor⊆ball 0 (radius/2)
  homotheties : ∀ j i x, (system j).maps i x=(system j).maps i 0+
    (Dilation.ratio ((system j).maps i) : ℝ) • x
  ratios : ∀ j i, 0 < (Dilation.ratio ((system j).maps i) : ℝ) ∧
    (Dilation.ratio ((system j).maps i) : ℝ) < 1
  separated_two : ∀ j, Pairwise (fun i k => Disjoint
    ((system j).maps i '' closedBall 0 (2*radius)) ((system j).maps k '' closedBall 0 (2*radius)))
  into_two : ∀ j i, (system j).maps i '' closedBall 0 (2*radius)⊆ball 0 radius
  separated_prescribed : ∀ j, Pairwise (fun i k => Disjoint
    ((system j).maps i '' closedBall 0 (A j*radius)) ((system j).maps k '' closedBall 0 (A j*radius)))
  into_prescribed : ∀ j i, (system j).maps i '' closedBall 0 (A j*radius)⊆ball 0 radius
  nonpolar : ∀ j, newtonianCapacityOn d (system j).attractor≠0
  capacity_tendsto : Tendsto (fun j => newtonianCapacityOn d (system j).attractor) atTop
    (𝓝 (newtonianCapacityOn d E))
  probability_tendsto : Tendsto (fun j => canonicalEquilibriumProbability d hd (system j).attractor
    (system j).attractor_compact (nonpolar j)) atTop (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE))
  charge_tendsto : Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (system j).attractor
    (system j).attractor_compact) atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE))
  energy_tendsto : Tendsto (fun j => newtonianEnergy d
    (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
      (nonpolar j) : Measure (GridSpace d))) atTop
    (𝓝 (newtonianEnergy d (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d))))
  dimension : ℕ → NNReal
  exact_dimension : ∀ j, HarmonicMeasure.IsExactDimensional
    (canonicalEquilibriumProbability d hd (system j).attractor (system j).attractor_compact
      (nonpolar j) : Measure (GridSpace d)) (dimension j) ∧
    HarmonicMeasure.upperHausdorffDim (canonicalEquilibriumProbability d hd (system j).attractor
      (system j).attractor_compact (nonpolar j) : Measure (GridSpace d))=(dimension j : ENNReal)
  dimension_liminf : target ≤ liminf (fun j => (dimension j : ℝ)) atTop
  dimension_liminf_ennreal : ENNReal.ofReal target ≤ liminf (fun j => (dimension j : ENNReal)) atTop

noncomputable def SelfSimilarApproximation.congr_source_target
    {d : ℕ} [NeZero d] (hd : 3 ≤ d) (E F : Set (GridSpace d))
    (hE : IsCompact E) (hF : IsCompact F) (hcapE : newtonianCapacityOn d E≠0)
    (hcapF : newtonianCapacityOn d F≠0) (A : ℕ → ℝ) (a b : ℝ)
    (hEF : E=F) (hab : a=b) (D : SelfSimilarApproximation d hd E hE hcapE A a) :
    SelfSimilarApproximation d hd F hF hcapF A b := by
  subst F
  subst b
  exact D

end HarmonicMeasure.Approximation

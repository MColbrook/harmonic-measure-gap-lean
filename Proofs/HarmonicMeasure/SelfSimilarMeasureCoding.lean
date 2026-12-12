module

public import HarmonicMeasure.SelfSimilarCylinders
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section


/-!
# Actual symbolic distribution of a spatial measure

The manuscript line778 distribution of the unique code is constructed as the
measure comap of the proved Borel coding embedding. Every measure carried by
the actual compact attractor is recovered exactly by the coding pushforward;
a probability remains a probability, and its literal prefix masses equal the
actual spatial K_w masses. No symbolic probability is assumed to exist.
-/

noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
  [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem coding_measurableEmbedding : MeasurableEmbedding S.coding :=
  (S.coding_continuous.isClosedEmbedding S.coding_injective).measurableEmbedding

/-- The actual distribution of the unique code of a spatial measure. -/
def symbolicMeasure (μ : Measure X) : Measure (ℕ → I) := Measure.comap S.coding μ

/-- Every spatial measure carried by K is exactly the coding pushforward of its
constructed symbolic distribution. -/
theorem codedMeasure_symbolicMeasure (μ : Measure X) (hfull : μ S.attractorᶜ = 0) :
    S.codedMeasure (S.symbolicMeasure μ) = μ := by
  change Measure.map S.coding (Measure.comap S.coding μ) = μ
  rw [S.coding_measurableEmbedding.map_comap]
  change μ.restrict S.attractor = μ
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  convert hfull using 1

/-- In particular, the normalized equilibrium probability has an actual
symbolic probability once its proved carrier is supplied. -/
theorem symbolicMeasure_isProbability (μ : Measure X) [IsProbabilityMeasure μ]
    (hfull : μ S.attractorᶜ = 0) : IsProbabilityMeasure (S.symbolicMeasure μ) := by
  constructor
  have hm := congrArg (fun ν : Measure X => ν Set.univ)
    (S.codedMeasure_symbolicMeasure μ hfull)
  change S.codedMeasure (S.symbolicMeasure μ) Set.univ = μ Set.univ at hm
  rw [codedMeasure, Measure.map_apply S.coding_continuous.measurable MeasurableSet.univ] at hm
  simpa only [Set.preimage_univ, measure_univ] using hm

/-- Literal cylinder probabilities for the constructed distribution of codes. -/
theorem symbolicMeasure_prefix (μ : Measure X) (hfull : μ S.attractorᶜ = 0) (w : List I) :
    S.symbolicMeasure μ {x | PiNat.res x w.length = w} = μ (S.attractorCylinder w) := by
  have h := S.codedMeasure_attractorCylinder (S.symbolicMeasure μ) w
  rw [S.codedMeasure_symbolicMeasure μ hfull] at h
  exact h.symm

end HarmonicMeasure.SelfSimilar.SimilaritySystem

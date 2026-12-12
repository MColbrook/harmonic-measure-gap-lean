module

public import HarmonicMeasure.SpatialPrefixComparison

@[expose] public section


/-! Exact finite-measure quotient form of the manuscript's prefix comparison.
Positive cylinder masses are explicit, as in Lemma2.3. The conversion retains
its actual normalized conditional ratio and introduces no Brownian claim. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

structure SpatialPrefixRatioComparison (μ : Measure X) (a b : ℝ) : Prop where
  prefix_pos : ∀ w : List I, 0<μ.real (S.attractorCylinder w)
  lower : ∀ (w : List I) (A : Set X), MeasurableSet A → A⊆S.attractor →
    a*μ.real A≤μ.real (S.wordMap w '' A)/μ.real (S.attractorCylinder w)
  upper : ∀ (w : List I) (A : Set X), MeasurableSet A → A⊆S.attractor →
    μ.real (S.wordMap w '' A)/μ.real (S.attractorCylinder w)≤b*μ.real A

theorem SpatialPrefixRatioComparison.to_mass {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (h : S.SpatialPrefixRatioComparison μ a b) (ha : 0≤a) (hb : 0≤b) :
    S.SpatialPrefixComparison μ a b := by
  constructor
  · intro w A hA hAK
    have hl := (le_div_iff₀ (h.prefix_pos w)).mp (h.lower w A hA hAK)
    apply (ENNReal.toReal_le_toReal
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
        (measure_ne_top μ _)) (measure_ne_top μ _)).mp
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,←measureReal_def,
      mul_assoc,mul_left_comm,mul_comm] using hl
  · intro w A hA hAK
    have hu := (div_le_iff₀ (h.prefix_pos w)).mp (h.upper w A hA hAK)
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
        (measure_ne_top μ _))).mp
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb,←measureReal_def,
      mul_assoc,mul_left_comm,mul_comm] using hu

theorem SpatialPrefixComparison.to_ratio {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (h : S.SpatialPrefixComparison μ a b) (ha : 0≤a) (hb : 0≤b)
    (hp : ∀ w : List I,0<μ.real (S.attractorCylinder w)) :
    S.SpatialPrefixRatioComparison μ a b := by
  refine ⟨hp,?_,?_⟩
  · intro w A hA hAK
    apply (le_div_iff₀ (hp w)).mpr
    have hl := ENNReal.toReal_mono (measure_ne_top μ _) (h.lower w A hA hAK)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,←measureReal_def,
      mul_assoc,mul_left_comm,mul_comm] using hl
  · intro w A hA hAK
    apply (div_le_iff₀ (hp w)).mpr
    have hu := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _))
        (measure_ne_top μ _)) (h.upper w A hA hAK)
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb,←measureReal_def,
      mul_assoc,mul_left_comm,mul_comm] using hu

theorem spatialPrefixRatioComparison_iff {μ : Measure X} [IsFiniteMeasure μ]
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    S.SpatialPrefixRatioComparison μ a b ↔
      (∀ w : List I,0<μ.real (S.attractorCylinder w)) ∧ S.SpatialPrefixComparison μ a b := by
  exact ⟨fun h => ⟨h.prefix_pos,SpatialPrefixRatioComparison.to_mass S h ha hb⟩,
    fun h => SpatialPrefixComparison.to_ratio S h.2 ha hb h.1⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem

module

public import HarmonicMeasure.SelfSimilarMeasureCoding

@[expose] public section


/-! Actual global measure comparisons, inverted and transported by the genuine
coding pushforward. These use no density-existence or exact-dimension premise. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
variable {Y : Type*} [MeasurableSpace Y]

theorem measure_le_inverse_smul_of_smul_le (μ ν : Measure Y) {a : ℝ} (ha : 0<a)
    (h : ENNReal.ofReal a • μ≤ν) : μ≤ENNReal.ofReal a⁻¹ • ν := by
  have hCoeff : ENNReal.ofReal a⁻¹*ENNReal.ofReal a=1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),inv_mul_cancel₀ ha.ne',ENNReal.ofReal_one]
  apply Measure.le_iff.mpr
  intro A hA
  have hb := Measure.le_iff.mp h A hA
  change ENNReal.ofReal a*μ A≤ν A at hb
  have hm := mul_le_mul' (le_refl (ENNReal.ofReal a⁻¹)) hb
  rw [← mul_assoc,hCoeff,one_mul] at hm
  exact hm

end HarmonicMeasure.Symbolic
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem codedMeasure_le_smul_of_domination (μ ν : Measure (ℕ → I)) {C : ℝ}
    (h : μ≤ENNReal.ofReal C • ν) : S.codedMeasure μ≤ENNReal.ofReal C • S.codedMeasure ν := by
  calc
    S.codedMeasure μ≤(ENNReal.ofReal C • ν).map S.coding :=
      Measure.map_mono h S.coding_continuous.measurable
    _ = ENNReal.ofReal C • S.codedMeasure ν :=
      Measure.map_smul _ S.coding_continuous.measurable.aemeasurable

theorem codedMeasure_mutual_domination_of_comparison
    (rho ν : Measure (ℕ → I)) {a b : ℝ} (ha : 0<a)
    (hLo : ENNReal.ofReal a • rho≤ν) (hHi : ν≤ENNReal.ofReal b • rho) :
    S.codedMeasure ν≤ENNReal.ofReal b • S.codedMeasure rho ∧
      S.codedMeasure rho≤ENNReal.ofReal a⁻¹ • S.codedMeasure ν :=
  ⟨S.codedMeasure_le_smul_of_domination ν rho hHi,
   S.codedMeasure_le_smul_of_domination rho ν
     (measure_le_inverse_smul_of_smul_le rho ν ha hLo)⟩

end HarmonicMeasure.SelfSimilar.SimilaritySystem

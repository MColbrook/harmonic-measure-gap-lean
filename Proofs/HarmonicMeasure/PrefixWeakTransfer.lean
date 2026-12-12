module

public import HarmonicMeasure.PrefixWeakBounds

@[expose] public section


/-!
# Every actual Cesaro cluster law inherits the full Borel prefix/tail bounds

No extension from cylinder bounds to arbitrary Borel tail events is assumed.
The actual restricted tail pushforward is compared on generating cylinders,
then the proved finite-measure algebra theorem gives the full comparison.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable [MeasurableSpace I] [BorelSpace I]

theorem PrefixComparison.cluster_prefix_tail_comparison
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0≤a) (hb : 0≤b)
    {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho)) :
    PrefixTailComparison (ν : Measure (ℕ → I)) rho a b := by
  have hMeasures (n : ℕ) (w : Fin n → I) :
      (ENNReal.ofReal a*(ν : Measure (ℕ → I)) (futureCylinder w)) • rho≤
        prefixTailMeasure (ν : Measure (ℕ → I)) w ∧
      prefixTailMeasure (ν : Measure (ℕ → I)) w≤
        (ENNReal.ofReal b*(ν : Measure (ℕ → I)) (futureCylinder w)) • rho := by
    let ca : ℝ≥0∞ := ENNReal.ofReal a*(ν : Measure (ℕ → I)) (futureCylinder w)
    let cb : ℝ≥0∞ := ENNReal.ofReal b*(ν : Measure (ℕ → I)) (futureCylinder w)
    have hca : ca≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν : Measure (ℕ → I)) _)
    have hcb : cb≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (ν : Measure (ℕ → I)) _)
    letI : IsFiniteMeasure (ca • rho) := by
      constructor
      change ca*rho univ<∞
      rw [measure_univ,mul_one]
      exact lt_top_iff_ne_top.mpr hca
    constructor
    · have hlow : ca • rho≤(1 : ℝ≥0∞) • prefixTailMeasure (ν : Measure (ℕ → I)) w := by
        apply le_of_futureCylinder_le ENNReal.one_ne_top
        intro m v
        simp only [Measure.smul_apply,smul_eq_mul,one_mul]
        rw [prefixTailMeasure_apply _ w _ (measurableSet_futureCylinder v)]
        exact (hpc.cluster_prefix_tail_clopen_bounds ha hb hν n w _ (isClopen_futureCylinder v)).1
      simpa only [one_smul] using hlow
    · apply le_of_futureCylinder_le hcb
      intro m v
      rw [prefixTailMeasure_apply _ w _ (measurableSet_futureCylinder v)]
      exact (hpc.cluster_prefix_tail_clopen_bounds ha hb hν n w _ (isClopen_futureCylinder v)).2
  constructor
  · intro n w D hD
    have h := Measure.le_iff.mp (hMeasures n w).1 D hD
    rw [Measure.smul_apply,prefixTailMeasure_apply _ w D hD] at h
    exact h
  · intro n w D hD
    have h := Measure.le_iff.mp (hMeasures n w).2 D hD
    rw [Measure.smul_apply,prefixTailMeasure_apply _ w D hD] at h
    exact h

end HarmonicMeasure.Symbolic

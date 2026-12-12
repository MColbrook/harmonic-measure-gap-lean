module

public import HarmonicMeasure.PrefixWeakTransfer
public import HarmonicMeasure.SymbolicErgodicity

@[expose] public section


/-!
# Genuine ergodic companion constructed from the manuscript prefix comparison

The probability is an actual weak cluster law of the actual Cesaro averages.
Stationarity, both global measure bounds, the full Borel conditional bounds,
and ergodicity are derived. None is added as an existence premise.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem PrefixTailComparison.ergodic_of_domination
    {ν rho : Measure (ℕ → I)} [IsProbabilityMeasure ν] [IsProbabilityMeasure rho]
    {a b : ℝ} (hTail : PrefixTailComparison ν rho a b)
    (hinv : MeasurePreserving shiftPlus ν ν) (ha : 0<a) (hb : 0<b)
    (hUpper : ν≤ENNReal.ofReal b • rho) : Ergodic shiftPlus ν := by
  let c : NNReal := ⟨a/b,(div_pos ha hb).le⟩
  have hc : 0<c := by change 0<a/b;exact div_pos ha hb
  have hCoeff : (c : ℝ≥0∞)*ENNReal.ofReal b=ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
    congr 1
    exact div_mul_cancel₀ _ hb.ne'
  apply ergodic_of_prefix_tail_lower hinv c hc
  intro n w D hD
  have hDom := Measure.le_iff.mp hUpper D hD
  change ν D≤ENNReal.ofReal b*rho D at hDom
  calc
    (c : ℝ≥0∞)*ν (futureCylinder w)*ν D≤
        (c : ℝ≥0∞)*ν (futureCylinder w)*(ENNReal.ofReal b*rho D) :=
      mul_le_mul' le_rfl hDom
    _ = ENNReal.ofReal a*ν (futureCylinder w)*rho D := by
      calc
        _ = ((c : ℝ≥0∞)*ENNReal.ofReal b)*ν (futureCylinder w)*rho D := by ring
        _ = _ := by rw [hCoeff]
    _ ≤ _ := hTail.lower n w D hD

variable [TopologicalSpace I] [DiscreteTopology I] [BorelSpace I]

theorem PrefixComparison.cluster_companion_properties
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0≤a) (hb : 0≤b)
    {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho)) :
    MeasurePreserving shiftPlus (ν : Measure (ℕ → I)) (ν : Measure (ℕ → I)) ∧
      ENNReal.ofReal a • rho≤(ν : Measure (ℕ → I)) ∧
      (ν : Measure (ℕ → I))≤ENNReal.ofReal b • rho ∧
      PrefixTailComparison (ν : Measure (ℕ → I)) rho a b := by
  have hInv : MeasurePreserving shiftPlus (ν : Measure (ℕ → I)) (ν : Measure (ℕ → I)) := by
    apply shift_measurePreserving_of_integral_invariance (I := I)
    intro g
    exact ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt continuous_shiftPlus hν
      (tendsto_integral_comp_sub_integral_cesaroPush shiftPlus continuous_shiftPlus rho g)
  have hLo : ENNReal.ofReal a • rho≤(ν : Measure (ℕ → I)) := by
    apply le_cluster_measure_of_uniform_le hν rho ha
    intro N
    exact le_cesaroPush_of_le_iterates shiftPlus rho (ENNReal.ofReal a • rho)
      (fun j => (hpc.iterate_bounds j).1) N
  have hHi : (ν : Measure (ℕ → I))≤ENNReal.ofReal b • rho := by
    apply cluster_measure_le_of_uniform_le hν rho hb
    intro N
    exact cesaroPush_le_of_iterates_le shiftPlus rho (ENNReal.ofReal b • rho)
      (fun j => (hpc.iterate_bounds j).2) N
  exact ⟨hInv,hLo,hHi,hpc.cluster_prefix_tail_comparison ha hb hν⟩

/-- Every actual Cesaro weak cluster law is ergodic when the source lower
comparison is strictly positive. -/
theorem PrefixComparison.ergodic_of_cesaro_cluster
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0<a) (hb : 0<b)
    {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho)) :
    Ergodic shiftPlus (ν : Measure (ℕ → I)) := by
  obtain ⟨hinv,hlo,hhi,htail⟩ := hpc.cluster_companion_properties ha.le hb.le hν
  exact htail.ergodic_of_domination hinv ha hb hhi

/-- Actual compactness constructs the full ergodic companion, including its
proved global densities and every Borel prefix/tail comparison. -/
theorem PrefixComparison.exists_ergodic_companion
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0<a) (hb : 0<b) :
    ∃ ν : ProbabilityMeasure (ℕ → I),
      Ergodic shiftPlus (ν : Measure (ℕ → I)) ∧
      ENNReal.ofReal a • rho≤(ν : Measure (ℕ → I)) ∧
      (ν : Measure (ℕ → I))≤ENNReal.ofReal b • rho ∧
      PrefixTailComparison (ν : Measure (ℕ → I)) rho a b ∧
      MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho) := by
  obtain ⟨ν,hν,hinv⟩ := exists_cesaro_stationary_probability rho
  obtain ⟨hInv,hLo,hHi,hTail⟩ := hpc.cluster_companion_properties ha.le hb.le hν
  exact ⟨ν,hTail.ergodic_of_domination hInv ha hb hHi,hLo,hHi,hTail,hν⟩

end HarmonicMeasure.Symbolic

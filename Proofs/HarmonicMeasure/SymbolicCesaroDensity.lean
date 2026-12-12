module

public import HarmonicMeasure.SymbolicCesaroBasics
public import HarmonicMeasure.CesaroOrder

@[expose] public section


/-!
# The actual Cesaro stationary law preserves proved bounded densities

Weak bounds pass through genuine clopen prefix indicators and then through
the actual generating prefix algebra to all Borel sets. The limit law is
the actual compactness cluster measure, not a surrogate invariant measure.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable [MeasurableSpace I] [BorelSpace I]

theorem cluster_measure_le_of_uniform_le
    {u : ℕ → ProbabilityMeasure (ℕ → I)} {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop u) (rho : Measure (ℕ → I)) [IsFiniteMeasure rho]
    {b : ℝ} (hb : 0≤b) (hbound : ∀ n : ℕ,(u n : Measure (ℕ → I))≤ENNReal.ofReal b • rho) :
    (ν : Measure (ℕ → I))≤ENNReal.ofReal b • rho := by
  rcases mapClusterPt_iff_ultrafilter.mp hν with ⟨U,hU,hUn⟩
  apply le_of_futureCylinder_le ENNReal.ofReal_ne_top
  intro n w
  have ht := tendsto_clopen_mass hUn (futureCylinder w) (isClopen_futureCylinder w)
  have hreal : ∀ j : ℕ,(u j : Measure (ℕ → I)).real (futureCylinder w)≤b*rho.real (futureCylinder w) := by
    intro j
    have he := Measure.le_iff.mp (hbound j) (futureCylinder w) (measurableSet_futureCylinder w)
    rw [Measure.smul_apply] at he
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top rho _)) he
    simpa only [measureReal_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] using hr
  have hr := le_of_tendsto ht (Filter.Eventually.of_forall hreal)
  rw [← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul hb]
  exact ENNReal.ofReal_le_ofReal hr

theorem le_cluster_measure_of_uniform_le
    {u : ℕ → ProbabilityMeasure (ℕ → I)} {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop u) (rho : Measure (ℕ → I)) [IsFiniteMeasure rho]
    {a : ℝ} (ha : 0≤a) (hbound : ∀ n : ℕ,ENNReal.ofReal a • rho≤(u n : Measure (ℕ → I))) :
    ENNReal.ofReal a • rho≤(ν : Measure (ℕ → I)) := by
  rcases mapClusterPt_iff_ultrafilter.mp hν with ⟨U,hU,hUn⟩
  letI : IsFiniteMeasure (ENNReal.ofReal a • rho) := by
    constructor
    change ENNReal.ofReal a*rho univ<∞
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top rho univ)
  have hglob : ENNReal.ofReal a • rho≤(1 : ℝ≥0∞) • (ν : Measure (ℕ → I)) := by
    apply le_of_futureCylinder_le ENNReal.one_ne_top
    intro n w
    have ht := tendsto_clopen_mass hUn (futureCylinder w) (isClopen_futureCylinder w)
    have hreal : ∀ j : ℕ,a*rho.real (futureCylinder w)≤(u j : Measure (ℕ → I)).real (futureCylinder w) := by
      intro j
      have he := Measure.le_iff.mp (hbound j) (futureCylinder w) (measurableSet_futureCylinder w)
      rw [Measure.smul_apply] at he
      have hr := ENNReal.toReal_mono (measure_ne_top (u j : Measure (ℕ → I)) _) he
      simpa only [measureReal_def,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] using hr
    have hr := ge_of_tendsto ht (Filter.Eventually.of_forall hreal)
    simp only [Measure.smul_apply,smul_eq_mul,one_mul]
    rw [← ofReal_measureReal,← ofReal_measureReal,← ENNReal.ofReal_mul ha]
    exact ENNReal.ofReal_le_ofReal hr
  simpa only [one_smul] using hglob

/-- Actual Cesaro compactness constructs a genuine stationary companion
inside the proved measure interval. No stationarity/existence premise is added. -/
theorem exists_stationary_companion_of_iterate_bounds
    (rho : Measure (ℕ → I)) [IsProbabilityMeasure rho] (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hlo : ∀ j : ℕ,ENNReal.ofReal a • rho≤(fun μ : Measure (ℕ → I) => μ.map shiftPlus)^[j] rho)
    (hhi : ∀ j : ℕ,(fun μ : Measure (ℕ → I) => μ.map shiftPlus)^[j] rho≤ENNReal.ofReal b • rho) :
    ∃ ν : ProbabilityMeasure (ℕ → I),
      MeasurePreserving shiftPlus (ν : Measure (ℕ → I)) (ν : Measure (ℕ → I)) ∧
      ENNReal.ofReal a • rho≤(ν : Measure (ℕ → I)) ∧
      (ν : Measure (ℕ → I))≤ENNReal.ofReal b • rho ∧
      MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho) := by
  obtain ⟨ν,hν,hinv⟩ := exists_cesaro_stationary_probability rho
  refine ⟨ν,hinv,?_,?_,hν⟩
  · apply le_cluster_measure_of_uniform_le hν rho ha
    intro n
    exact le_cesaroPush_of_le_iterates shiftPlus rho (ENNReal.ofReal a • rho) hlo n
  · apply cluster_measure_le_of_uniform_le hν rho hb
    intro n
    exact cesaroPush_le_of_iterates_le shiftPlus rho (ENNReal.ofReal b • rho) hhi n

end HarmonicMeasure.Symbolic

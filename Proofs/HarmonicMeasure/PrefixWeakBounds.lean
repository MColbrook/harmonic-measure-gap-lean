module

public import HarmonicMeasure.PrefixTailMeasure

@[expose] public section


/-! Actual prefix/tail comparisons pass to every actual Cesaro weak cluster
law on clopen events, by continuous prefix indicators and proved finite masses. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal Topology BoundedContinuousFunction
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
variable [MeasurableSpace I] [BorelSpace I]

theorem PrefixComparison.cluster_prefix_tail_real_bounds
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0≤a) (hb : 0≤b)
    {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho))
    (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)) (hD : IsClopen D) :
    a*(ν : Measure (ℕ → I)).real (futureCylinder w)*rho.real D≤
      (ν : Measure (ℕ → I)).real (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) ∧
      (ν : Measure (ℕ → I)).real (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤
        b*(ν : Measure (ℕ → I)).real (futureCylinder w)*rho.real D := by
  rcases mapClusterPt_iff_ultrafilter.mp hν with ⟨U,hU,hUn⟩
  have hE : IsClopen (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) :=
    (isClopen_futureCylinder w).inter (hD.preimage (continuous_shiftPlus.iterate n))
  have hS := tendsto_clopen_mass hUn (futureCylinder w) (isClopen_futureCylinder w)
  have hEt := tendsto_clopen_mass hUn _ hE
  have hreal (j : ℕ) :
      let μ := cesaroProbability shiftPlus continuous_shiftPlus rho j
      a*(μ : Measure (ℕ → I)).real (futureCylinder w)*rho.real D≤
        (μ : Measure (ℕ → I)).real (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) ∧
        (μ : Measure (ℕ → I)).real (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤
          b*(μ : Measure (ℕ → I)).real (futureCylinder w)*rho.real D := by
    let μ := cesaroProbability shiftPlus continuous_shiftPlus rho j
    obtain ⟨hl,hu⟩ := hpc.cesaro_prefix_tail_bounds j n w D hD.isOpen.measurableSet
    change ENNReal.ofReal a*(μ : Measure (ℕ → I)) (futureCylinder w)*rho D≤
      (μ : Measure (ℕ → I)) (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) at hl
    change (μ : Measure (ℕ → I)) (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤
      ENNReal.ofReal b*(μ : Measure (ℕ → I)) (futureCylinder w)*rho D at hu
    have hlR := ENNReal.toReal_mono (measure_ne_top (μ : Measure (ℕ → I)) _) hl
    have htop : ENNReal.ofReal b*(μ : Measure (ℕ → I)) (futureCylinder w)*rho D≠∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top (μ : Measure (ℕ → I)) _)) (measure_ne_top rho D)
    have huR := ENNReal.toReal_mono htop hu
    constructor
    · simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha] using hlR
    · simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofReal hb] using huR
  constructor
  · exact le_of_tendsto_of_tendsto ((hS.const_mul a).mul_const (rho.real D)) hEt
      (Filter.Eventually.of_forall (fun j => (hreal j).1))
  · exact le_of_tendsto_of_tendsto hEt ((hS.const_mul b).mul_const (rho.real D))
      (Filter.Eventually.of_forall (fun j => (hreal j).2))

theorem PrefixComparison.cluster_prefix_tail_clopen_bounds
    {rho : Measure (ℕ → I)} [IsProbabilityMeasure rho] {a b : ℝ}
    (hpc : PrefixComparison rho a b) (ha : 0≤a) (hb : 0≤b)
    {ν : ProbabilityMeasure (ℕ → I)}
    (hν : MapClusterPt ν atTop (cesaroProbability shiftPlus continuous_shiftPlus rho))
    (n : ℕ) (w : Fin n → I) (D : Set (ℕ → I)) (hD : IsClopen D) :
    ENNReal.ofReal a*(ν : Measure (ℕ → I)) (futureCylinder w)*rho D≤
      (ν : Measure (ℕ → I)) (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D) ∧
      (ν : Measure (ℕ → I)) (futureCylinder w ∩ shiftPlus^[n] ⁻¹' D)≤
        ENNReal.ofReal b*(ν : Measure (ℕ → I)) (futureCylinder w)*rho D := by
  obtain ⟨hl,hu⟩ := hpc.cluster_prefix_tail_real_bounds ha hb hν n w D hD
  have hS : 0≤(ν : Measure (ℕ → I)).real (futureCylinder w) := measureReal_nonneg
  constructor
  · have h := ENNReal.ofReal_le_ofReal hl
    rw [ENNReal.ofReal_mul (mul_nonneg ha hS),ENNReal.ofReal_mul ha,
      ofReal_measureReal,ofReal_measureReal,ofReal_measureReal] at h
    exact h
  · have h := ENNReal.ofReal_le_ofReal hu
    rw [ENNReal.ofReal_mul (mul_nonneg hb hS),ENNReal.ofReal_mul hb,
      ofReal_measureReal,ofReal_measureReal,ofReal_measureReal] at h
    exact h

end HarmonicMeasure.Symbolic

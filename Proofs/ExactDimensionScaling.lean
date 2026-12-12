module

public import HarmonicMeasure.MeasureExactTransport
public import HarmonicMeasure.SelfSimilarCoding
public import NewtonianCanonical

@[expose] public section


/-! Exact dimensionality is unchanged by a finite positive scalar. This
reuses the independently reviewed bounded-mutual-density proof, with its
constants instantiated at the actual scalar and reciprocal. The actual
canonical charge equals capacity times every actual minimizing probability. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal NNReal
namespace HarmonicMeasure

theorem IsExactDimensional.smul {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {s : ℝ≥0}
    (h : IsExactDimensional μ s) (a : ℝ≥0∞) (ha0 : a≠0) (hat : a≠⊤) :
    IsExactDimensional (a • μ) s := by
  letI : IsFiniteMeasure (a • μ) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hat) (measure_lt_top μ univ)⟩
  have ha : 0<a.toReal := ENNReal.toReal_pos ha0 hat
  have hInv : ENNReal.ofReal (a.toReal)⁻¹=a⁻¹ := by
    rw [←ENNReal.toReal_inv]
    exact ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr ha0)
  have hForward : μ≤ENNReal.ofReal (a.toReal)⁻¹ • (a • μ) := by
    simp only [hInv,smul_smul,ENNReal.inv_mul_cancel ha0 hat,one_smul,le_refl]
  have hBackward : a • μ≤ENNReal.ofReal a.toReal • μ := by
    simp only [ENNReal.ofReal_toReal hat,le_refl]
  exact h.of_mutual_domination (inv_pos.mpr ha) ha hForward hBackward

end HarmonicMeasure
namespace HarmonicMeasure.Heat

theorem canonical_coded_isExactDimensional {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s) :
    IsExactDimensional (canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact) s := by
  let π : ProbabilityMeasure (Ambient d) := ⟨S.codedMeasure ν,inferInstance⟩
  rw [canonicalCapacitaryMeasure_eq_smul_minimizing_probability d hd S.attractor
    S.attractor_compact hcap π (S.codedMeasure_carried_by_attractor ν) hE]
  exact hExact.smul (newtonianCapacityOn d S.attractor) hcap
    (newtonianCapacityOn_ne_top d S.attractor S.attractor_compact
      (nonempty_of_newtonianCapacityOn_ne_zero d S.attractor hcap))

end HarmonicMeasure.Heat

module
public import PalomarStatementDefinitions
public import HarmonicMeasure.Relaxation.Defs
public import HarmonicMeasure.ScalarMoments
public import HarmonicMeasure.Algebra

/-! Fixed scalar-definition contracts for the compact Palomar statement.
The finite closed-interval C¹ cover is identical. Weight/minorant Prop
structures are converted to and from conjunctions without changing a field.
The feasible probability measures and actual integrals are preserved. -/
@[expose] public section

set_option backward.proofsInPublic true

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology ContDiff
namespace PalomarHarmonic.FixedScalarDefinitions

 theorem piecewiseC1_iff (G : ℝ→ℝ) :
    PalomarHarmonic.PiecewiseC1 G ↔ HarmonicMeasure.Relaxation.PiecewiseC1 G := Iff.rfl

 theorem isWeight_iff (G : ℝ→ℝ) :
    PalomarHarmonic.IsWeight G ↔ HarmonicMeasure.Relaxation.IsWeight G := by
  constructor
  · rintro ⟨hn,hL,hP,hm⟩
    exact ⟨hn,hL,hP,hm⟩
  · intro h
    exact ⟨h.nonnegative,h.lipschitz,h.piecewise_c1,h.gamma_monotone⟩

 theorem admissible_eq (m : ℕ) (h t : ℝ) :
    PalomarHarmonic.admissible m h t = HarmonicMeasure.Relaxation.EndpointAdmissible m h t := rfl

 theorem endpoint_eq (m : ℕ) (G : ℝ→ℝ) (h t : ℝ) :
    PalomarHarmonic.endpoint m G h t = HarmonicMeasure.Relaxation.endpoint m G h t := rfl

 theorem cutoff_eq (ε z : ℝ) :
    PalomarHarmonic.cutoff ε z = HarmonicMeasure.Relaxation.cutoff ε z := rfl

 theorem cutoffWeight_eq (G : ℝ→ℝ) (ε z : ℝ) :
    PalomarHarmonic.cutoffWeight G ε z = HarmonicMeasure.Relaxation.cutoffWeight G ε z := rfl

 theorem isMinorant_iff (m : ℕ) (G B : ℝ→ℝ) :
    PalomarHarmonic.IsMinorant m G B ↔ HarmonicMeasure.Relaxation.IsMinorant m G B := by
  constructor
  · rintro ⟨hw,hc,hl,hu⟩
    exact ⟨(isWeight_iff G).mp hw,hc,hl,hu⟩
  · intro h
    exact ⟨(isWeight_iff G).mpr h.weight,h.continuous,h.lower,h.uniform_bound⟩

 theorem feasible_eq (m : ℕ) :
    PalomarHarmonic.feasible m = HarmonicMeasure.Relaxation.feasibleParameters m := by
  ext u
  constructor
  · rintro ⟨hu,ν,hν,hInt,hmean,hMinor⟩
    refine ⟨hu,ν,hν,hInt,hmean,?_⟩
    intro G B hGB
    exact hMinor G B ((isMinorant_iff m G B).mpr hGB)
  · rintro ⟨hu,ν,hν,hInt,hmean,hMinor⟩
    refine ⟨hu,ν,hν,hInt,hmean,?_⟩
    intro G B hGB
    exact hMinor G B ((isMinorant_iff m G B).mp hGB)

 theorem scalarValue_eq (m : ℕ) :
    PalomarHarmonic.scalarValue m = HarmonicMeasure.Relaxation.value m := by
  unfold PalomarHarmonic.scalarValue HarmonicMeasure.Relaxation.value
  rw [feasible_eq]

 theorem obstruction_eq (m : ℕ) :
    PalomarHarmonic.obstruction m = HarmonicMeasure.Obstruction.lowerBound m := rfl

 theorem quadraticCoefficient_eq (m a : ℝ) :
    PalomarHarmonic.quadraticCoefficient m a = HarmonicMeasure.quadraticCoefficient m a := rfl

 theorem positiveRoot_eq (m a : ℝ) :
    PalomarHarmonic.positiveRoot m a = HarmonicMeasure.positiveRoot m a := rfl

 theorem tau_eq : PalomarHarmonic.tau = HarmonicMeasure.Scalar.tau := rfl

 theorem cubicWeight_eq (z : ℝ) :
    PalomarHarmonic.cubicWeight z = HarmonicMeasure.Scalar.weight z := rfl

 theorem J0_eq (t : ℝ) : PalomarHarmonic.J0 t = HarmonicMeasure.Scalar.moment0 t := rfl

 theorem J1_eq (t : ℝ) : PalomarHarmonic.J1 t = HarmonicMeasure.Scalar.moment1 t := rfl

 theorem cubic_eq_integral (t p : ℝ) :
    PalomarHarmonic.cubic t p = HarmonicMeasure.Scalar.integralCubic t p := by
  simp only [PalomarHarmonic.cubic,J0_eq,J1_eq,cubicWeight_eq,
    HarmonicMeasure.Scalar.integralCubic]
  ring

 theorem cubic_eq_native (t p : ℝ) (ht : 0≤t) :
    PalomarHarmonic.cubic t p = HarmonicMeasure.Scalar.cubic t p :=
  (cubic_eq_integral t p).trans (HarmonicMeasure.Scalar.integralCubic_eq_cubic t p ht)

end PalomarHarmonic.FixedScalarDefinitions

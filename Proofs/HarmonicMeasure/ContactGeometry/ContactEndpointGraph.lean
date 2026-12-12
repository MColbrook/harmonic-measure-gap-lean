module

public import HarmonicMeasure.ContactGeometry.ContactRadius
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section


/-! The genuine maximal-contact endpoint graph is Lebesgue null, by
measurability and Tonelli with singleton vertical sections. -/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace HarmonicMeasure.Contact

def contactEndpointGraph (d : ℕ) (v : Ambient d → ℝ) : Set (ℝ × Ambient d) :=
  {p | 0 < p.1 ∧ ENNReal.ofReal p.1 = maximalContactRadius d v p.2}

theorem contactEndpointGraph_measurable (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) :
    MeasurableSet (contactEndpointGraph d v) := by
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_eq_fun measurable_fst.ennreal_ofReal
      ((maximalContactRadius_measurable d v hv).comp measurable_snd))

theorem contactEndpointGraph_section_null (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    (volume : Measure ℝ) ((fun r : ℝ => (r, x)) ⁻¹' contactEndpointGraph d v) = 0 := by
  have hsub : ((fun r : ℝ => (r, x)) ⁻¹' contactEndpointGraph d v) ⊆
      {(maximalContactRadius d v x).toReal} := by
    intro r hr
    change 0 < r ∧ ENNReal.ofReal r = maximalContactRadius d v x at hr
    change r = (maximalContactRadius d v x).toReal
    have h := congrArg ENNReal.toReal hr.2
    simpa only [ENNReal.toReal_ofReal hr.1.le] using h
  exact measure_mono_null hsub (measure_singleton _)

theorem contactEndpointGraph_null (d : ℕ) (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) :
    ((volume : Measure ℝ).prod (volume : Measure (Ambient d))) (contactEndpointGraph d v) = 0 := by
  rw [Measure.prod_apply_symm (contactEndpointGraph_measurable d v hv)]
  simp only [contactEndpointGraph_section_null, lintegral_zero]

end HarmonicMeasure.Contact


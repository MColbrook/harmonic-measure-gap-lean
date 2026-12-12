module

public import ActualMatrixEndpointLaw

@[expose] public section


/-! The actual normalized endpoint lower bound follows from a genuine
contact ball and its normalized scale. No desired endpoint length is a
geometric assumption. This connects the source trimming contact radius
to the previously proved actual scalar law. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace HarmonicMeasure.Contact

theorem physicalContactEndpoint_ge_of_contact (d : ℕ) (v : Ambient d → ℝ)
    (x : Ambient d) {r : ℝ} (hr : r∈contactRadii d v x) (hr1 : r≤1) :
    r≤physicalContactEndpoint d v x := by
  have hle : ENNReal.ofReal r≤min (maximalContactRadius d v x) 1 :=
    le_min (contactRadius_le_maximal d v x r hr)
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr1)
  have h := ENNReal.toReal_mono (physicalContactEndpoint_finite d v x) hle
  simpa only [ENNReal.toReal_ofReal hr.1.le,physicalContactEndpoint] using h

theorem normalizedContactEndpoint_lower_of_contact (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) {r η : ℝ}
    (hr : r∈contactRadii (m+1) v x) (hr1 : r≤1) (hη2 : η≤2)
    (hScale : η≤r*‖gradient v x‖/v x) : η≤normalizedContactEndpoint m v x := by
  rw [normalizedContactEndpoint,normalizedRadius_eq_mul_radialScale m v x hpos]
  apply le_min hη2
  have hc : 0≤radialScale m v x := div_nonneg (norm_nonneg _) hpos.le
  have hR := physicalContactEndpoint_ge_of_contact (m+1) v x hr hr1
  have hS : η≤r*radialScale m v x := by simpa only [radialScale,mul_div_assoc] using hScale
  exact hS.trans (mul_le_mul_of_nonneg_right hR hc)

end HarmonicMeasure.Contact

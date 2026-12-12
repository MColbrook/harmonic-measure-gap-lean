module

public import FullWeightDifferentiability
public import RadialEnvelopeDerivative

@[expose] public section


/-! Literal full-domain cutoff identities used to discard the z>2 tail.
The mixed cofactor cancels algebraically in this region. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HarmonicMeasure.Contact

theorem fullCutoffWeight_zero_of_le (G : ℝ → ℝ) {ε z : ℝ} (hε : 0<ε) (hz : z≤ε) :
    fullCutoffWeight G ε z=0 := by
  simp only [fullCutoffWeight,Relaxation.cutoff_eq_zero hε hz,mul_zero]

theorem fullCutoffWeight_deriv_zero_of_lt (G : ℝ → ℝ) {ε z : ℝ} (hε : 0<ε) (hz : z<ε) :
    deriv (fullCutoffWeight G ε) z=0 := by
  have hEq : fullCutoffWeight G ε=ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hz] with w hw
    exact fullCutoffWeight_zero_of_le G hε (show w≤ε from le_of_lt hw)
  exact ((hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq hEq).deriv

theorem radialIntegrand_fullCutoff_zero_below (G : ℝ → ℝ) {ε z : ℝ} (hε : 0<ε) (hz : z<ε)
    (J M : ℝ) :
    radialIntegrand J M (fullCutoffWeight G ε z) (deriv (fullCutoffWeight G ε) z) z=0 := by
  rw [fullCutoffWeight_zero_of_le G hε hz.le,fullCutoffWeight_deriv_zero_of_lt G hε hz]
  unfold radialIntegrand
  ring

theorem fullCutoffWeight_above_two (G : ℝ → ℝ) {ε z : ℝ} (hε : 0<ε) (hε1 : ε<1) (hz : 2<z) :
    fullCutoffWeight G ε z=2*G 2/z := by
  unfold fullCutoffWeight continuedRadialWeight
  rw [if_pos hz,Relaxation.cutoff_eq_one hε (by linarith),mul_one]

theorem fullCutoffWeight_hasDerivAt_above_two (G : ℝ → ℝ) {ε z : ℝ}
    (hε : 0<ε) (hε1 : ε<1) (hz : 2<z) :
    HasDerivAt (fullCutoffWeight G ε) (-(2*G 2)/z^2) z := by
  have hEq : fullCutoffWeight G ε=ᶠ[𝓝 z] (fun w : ℝ => 2*G 2/w) := by
    filter_upwards [Ioi_mem_nhds hz] with w hw
    exact fullCutoffWeight_above_two G hε hε1 hw
  have hD : HasDerivAt (fun w : ℝ => 2*G 2/w) (-(2*G 2)/z^2) z := by
    convert! (hasDerivAt_const z (2*G 2)).fun_div (hasDerivAt_id z) (by linarith : z≠0) using 1 <;>simp
  exact hD.congr_of_eventuallyEq hEq

theorem radialIntegrand_fullCutoff_above_two (G : ℝ → ℝ) {ε z : ℝ}
    (hε : 0<ε) (hε1 : ε<1) (hz : 2<z) (J M : ℝ) :
    radialIntegrand J M (fullCutoffWeight G ε z) (deriv (fullCutoffWeight G ε) z) z=
      2*G 2*J*(z-2)/z^3 := by
  rw [fullCutoffWeight_above_two G hε hε1 hz,(fullCutoffWeight_hasDerivAt_above_two G hε hε1 hz).deriv]
  unfold radialIntegrand
  field_simp [ne_of_gt (show 0<z by linarith)]
  <;>ring

theorem radialIntegrand_fullCutoff_nonneg_above_two {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε z : ℝ} (hε : 0<ε) (hε1 : ε<1) (hz : 2<z) (J M : ℝ) (hJ : 0≤J) :
    0≤radialIntegrand J M (fullCutoffWeight G ε z) (deriv (fullCutoffWeight G ε) z) z := by
  rw [radialIntegrand_fullCutoff_above_two G hε hε1 hz]
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  positivity

end HarmonicMeasure.Contact

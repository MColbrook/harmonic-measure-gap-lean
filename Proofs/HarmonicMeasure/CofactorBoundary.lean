module

public import HarmonicMeasure.CofactorComparison
public import Mathlib.Analysis.Matrix.Order

@[expose] public section


noncomputable section
open Set Filter Matrix
open scoped Topology BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

/-- Closed-contact cofactor positivity, including singular matrices. -/
theorem adjugate_posSemidef_of_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosSemidef) : A.adjugate.PosSemidef := by
  have hpos (ε : ℝ) (hε : 0<ε) : (A+ε • 1).PosDef := by
    have hOne : (ε • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
      Matrix.PosDef.one.smul hε
    simpa only [add_comm] using hOne.add_posSemidef hA
  have hcont : Continuous (fun ε : ℝ => (A+ε • 1).adjugate) :=
    (show Continuous (fun ε : ℝ => A+ε • 1) by fun_prop).matrix_adjugate
  have hae : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (A+ε • 1).adjugate.PosSemidef := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact adjugate_posSemidef (hpos ε hε)
  have hl : Tendsto (fun ε : ℝ => (A+ε • 1).adjugate) (𝓝[>] (0 : ℝ))
      (𝓝 (A+(0 : ℝ) • 1).adjugate) :=
    (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hb := Matrix.posSemidef_is_closed.mem_of_tendsto hl hae
  simpa only [Set.mem_setOf_eq, zero_smul, add_zero] using hb

theorem cofactorQuadratic_nonnegative_semidefinite {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef) (u : Fin m → ℝ) :
    0≤cofactorQuadratic A u := by
  unfold cofactorQuadratic
  rw [transpose_quadratic_eq]
  simpa only [star_trivial] using
    (adjugate_posSemidef_of_posSemidef hA).dotProduct_mulVec_nonneg u

theorem mixed_hessian_term_lower_semidefinite {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosSemidef)
    (u : Fin m → ℝ) (h h₀ z : ℝ) (hz : 0≤z) (hh : h≤h₀) :
    h*A.det ≤ h₀*A.det+z*cofactorQuadratic A u := by
  have hd := hA.det_nonneg
  have hq := cofactorQuadratic_nonnegative_semidefinite hA u
  nlinarith [mul_nonneg hz hq, mul_nonneg (sub_nonneg.mpr hh) hd]

/-- The literal continued-weight cancellation in the radial integrand. -/
theorem radialIntegrand_continuation (J M g z : ℝ) (hz : z ≠ 0) :
    radialIntegrand J M (2*g/z) (-2*g/z^2) z = 2*g*J*(z-2)/z^3 := by
  unfold radialIntegrand
  field_simp [hz]
  <;> ring

theorem radialIntegrand_nonnegative_above_two (J M g z : ℝ)
    (hJ : 0≤J) (hg : 0≤g) (hz : 2<z) :
    0≤radialIntegrand J M (2*g/z) (-2*g/z^2) z := by
  rw [radialIntegrand_continuation J M g z (ne_of_gt (by linarith : 0<z))]
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)


end HarmonicMeasure.Contact

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Tactic

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

/-- Positive definiteness makes the actual adjugate positive semidefinite. -/
theorem adjugate_posSemidef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) : A.adjugate.PosSemidef := by
  have hd : 0<A.det := hA.det_pos
  have heq : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul]
    simp [Ring.inverse_eq_inv', hd.ne']
  rw [heq]
  exact hA.inv.posSemidef.smul hd.le

/-- A real quadratic form is invariant under transposing its matrix. -/
theorem transpose_quadratic_eq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    u ⬝ᵥ (A.transpose *ᵥ u) = u ⬝ᵥ (A *ᵥ u) := by
  simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- This is u^T cof(A) u, since cof(A) is the transpose of adj(A). -/
def cofactorQuadratic {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) : ℝ :=
  u ⬝ᵥ (A.adjugate.transpose *ᵥ u)

theorem cofactorQuadratic_nonnegative {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (u : Fin m → ℝ) : 0≤cofactorQuadratic A u := by
  unfold cofactorQuadratic
  rw [transpose_quadratic_eq]
  simpa only [star_trivial] using (adjugate_posSemidef hA).dotProduct_mulVec_nonneg u

/-- The mixed Hessian contribution has the sign required in Section 5. -/
theorem mixed_hessian_term_lower {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (u : Fin m → ℝ) (h h₀ z : ℝ) (hz : 0≤z) (hh : h≤h₀) :
    h*A.det ≤ h₀*A.det+z*cofactorQuadratic A u := by
  have hdet := hA.det_pos.le
  have hquad := cofactorQuadratic_nonnegative hA u
  nlinarith [mul_nonneg hz hquad, mul_nonneg (sub_nonneg.mpr hh) hdet]

/-- The literal radial integrand (5.3), for the current weight and derivative. -/
def radialIntegrand (J M L D z : ℝ) : ℝ :=
  -J*L/z^2+M*L/z+D*(J/z+M-J)

theorem radialIntegrand_mono_in_M (J M h L D z : ℝ) (hz : 0<z)
    (hM : h*J≤M) (hΓ : 0≤L+z*D) :
    radialIntegrand J (h*J) L D z ≤ radialIntegrand J M L D z := by
  have hc : 0≤L/z+D := by
    convert div_nonneg hΓ hz.le using 1
    field_simp [hz.ne']
    <;> ring
  have heq : radialIntegrand J M L D z-radialIntegrand J (h*J) L D z =
      (M-h*J)*(L/z+D) := by unfold radialIntegrand; ring
  have hn := mul_nonneg (sub_nonneg.mpr hM) hc
  rw [← heq] at hn
  linarith


end HarmonicMeasure.Contact

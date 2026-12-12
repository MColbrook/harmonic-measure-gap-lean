module

public import HarmonicMeasure.ContactGeometry.InteriorJacobian
public import HarmonicMeasure.MatrixScalarComparison

@[expose] public section


/-! Algebraic cofactor transport used by the actual contact branch derivative.
This reuses the already proved mixedJacobian and transpose-quadratic identity.
No invertibility hypothesis is needed for this linear-system identity.
-/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

theorem mixedJacobian_of_linear_system {m : ℕ} (T : Matrix (Fin m) (Fin m) ℝ)
    (u q : Fin m → ℝ) (h₀ z : ℝ)
    (hEq : (1 - z • T) *ᵥ q = z • u) :
    Matrix.det (1 - z • T) * (h₀ + u ⬝ᵥ q) = mixedJacobian T u h₀ z := by
  let A := (1 : Matrix (Fin m) (Fin m) ℝ) - z • T
  have hAdj : A.adjugate *ᵥ (A *ᵥ q) = A.det • q := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hVec : A.det • q = z • (A.adjugate *ᵥ u) := by
    rw [← hAdj, hEq, Matrix.mulVec_smul]
  have hDot := congrArg (fun w : Fin m → ℝ => u ⬝ᵥ w) hVec
  simp only [dotProduct_smul] at hDot
  unfold mixedJacobian cofactorQuadratic
  rw [transpose_quadratic_eq]
  dsimp [A] at hDot
  nlinarith

end HarmonicMeasure.Contact


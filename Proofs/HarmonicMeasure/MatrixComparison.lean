module

public import HarmonicMeasure.ContactRatio
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section


/-!
Actual Hermitian-matrix versions of Section 5's contact determinant comparison.
The diagonalization and positivity tools are Mathlib's spectral theorem and
positive-matrix development, credited in their pinned source to Alexander
Bentkamp, Mohanad Ahmed and contributors. No determinant comparison is a premise.
-/

noncomputable section
open Set Matrix Unitary
open scoped BigOperators ComplexOrder

namespace HarmonicMeasure.Contact

theorem shifted_spectral_form {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (z : ℝ) :
    1-z • T =
      Unitary.conjStarAlgAut ℝ _ hT.eigenvectorUnitary
        (Matrix.diagonal (fun i => 1-z*hT.eigenvalues i)) := by
  have hd : (Matrix.diagonal (fun i => 1-z*hT.eigenvalues i) : Matrix (Fin m) (Fin m) ℝ) =
      1-z • Matrix.diagonal hT.eigenvalues := by
    ext i j
    by_cases hij : i=j
    · subst j
      simp
    · simp [Matrix.diagonal, hij]
  rw [hd, map_sub, map_one, map_smul]
  simpa using congrArg (fun A : Matrix (Fin m) (Fin m) ℝ => 1-z • A) hT.spectral_theorem

theorem shifted_posDef_iff {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (z : ℝ) :
    (1-z • T).PosDef ↔ ∀ i, 0<1-z*hT.eigenvalues i := by
  rw [shifted_spectral_form hT z]
  simp only [Unitary.conjStarAlgAut_apply, isUnit_coe.posDef_star_right_conjugate_iff]
  convert! (Matrix.posDef_diagonal_iff (d := fun i => 1-z*hT.eigenvalues i)) using 1

theorem shifted_posSemidef_iff {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (z : ℝ) :
    (1-z • T).PosSemidef ↔ ∀ i, 0≤1-z*hT.eigenvalues i := by
  rw [shifted_spectral_form hT z]
  simp only [Unitary.conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff]
  convert! (Matrix.posSemidef_diagonal_iff (d := fun i => 1-z*hT.eigenvalues i)) using 1

/-- The product is identified with the actual determinant, for every real z. -/
theorem shifted_det_eq_product {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (z : ℝ) :
    Matrix.det (1-z • T) = ∏ i, (1-z*hT.eigenvalues i) := by
  have hu : Matrix.det (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.det (star (hT.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)) = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one, Unitary.coe_star] using
      congrArg Matrix.det (Unitary.coe_mul_star_self hT.eigenvectorUnitary)
  rw [shifted_spectral_form hT z, Unitary.conjStarAlgAut_apply,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  rw [mul_right_comm, hu, one_mul]

theorem eigenvalue_trace {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) {h : ℝ} (ht : T.trace = -h) :
    (∑ i, hT.eigenvalues i) = -h := by
  simpa using hT.trace_eq_sum_eigenvalues.symm.trans ht

/-- Actual determinant-ratio monotonicity on every nonnegative convex contact domain. -/
theorem matrix_ratio_antitoneOn {m : ℕ} (hm : 1≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (h : ℝ)
    (ht : T.trace = -h) (D : Set ℝ) (hD : Convex ℝ D)
    (hnonneg : ∀ z ∈ D, 0≤z) (hc : ∀ z ∈ D, (1-z • T).PosDef) :
    AntitoneOn (fun z => Matrix.det (1-z • T)/(1+h*z/(m : ℝ))^m) D := by
  have hf : ∀ z ∈ D, ∀ i, 0<1-z*hT.eigenvalues i :=
    fun z hz => (shifted_posDef_iff hT z).mp (hc z hz)
  have ha := jacobianRatio_antitoneOn hm hT.eigenvalues h (eigenvalue_trace hT ht)
    D hD hnonneg hf
  intro x hx y hy hxy
  simpa only [shifted_det_eq_product hT, jacobianRatio] using ha hx hy hxy

theorem matrix_ratio_bounds {m : ℕ} (hm : 1≤m)
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.IsHermitian) (h X : ℝ) (hX : 0<X)
    (ht : T.trace = -h) (hc : ∀ z ∈ Ico (0 : ℝ) X, (1-z • T).PosDef)
    (z : ℝ) (hz : z ∈ Ico (0 : ℝ) X) :
    0<Matrix.det (1-z • T)/(1+h*z/(m : ℝ))^m ∧
      Matrix.det (1-z • T)/(1+h*z/(m : ℝ))^m ≤ 1 := by
  have hf : ∀ w ∈ Ico (0 : ℝ) X, ∀ i, 0<1-w*hT.eigenvalues i :=
    fun w hw => (shifted_posDef_iff hT w).mp (hc w hw)
  simpa only [shifted_det_eq_product hT, jacobianRatio] using
    jacobianRatio_bounds hm hT.eigenvalues h X hX (eigenvalue_trace hT ht) hf z hz

/-- Closed-endpoint admissibility follows from positive semidefiniteness,
including the singular boundary. -/
theorem semidefinite_endpoint_trace {m : ℕ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : T.IsHermitian) (h t : ℝ) (ht : T.trace = -h)
    (hc : (1-t • T).PosSemidef) : -(m : ℝ)≤h*t := by
  have hf := (shifted_posSemidef_iff hT t).mp hc
  have hs : 0≤∑ i : Fin m, (1-t*hT.eigenvalues i) := Finset.sum_nonneg (fun i _ => hf i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, eigenvalue_trace hT ht] at hs
  nlinarith


end HarmonicMeasure.Contact

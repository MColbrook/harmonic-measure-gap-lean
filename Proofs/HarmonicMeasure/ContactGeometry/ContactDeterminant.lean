module

public import HarmonicMeasure.ContactGeometry.AdaptedFrame
public import HarmonicMeasure.ContactGeometry.ContactArea
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section


/-! The determinant of the actual contact derivative equals the paper's
normalized tangent determinant in a genuinely available adapted frame. -/
noncomputable section
open MeasureTheory Set Filter Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

def orthonormalMatrix (m : ℕ) (A : Ambient (m + 1) →L[ℝ] Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap

theorem orthonormalMatrix_apply (m : ℕ) (A : Ambient (m + 1) →L[ℝ] Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (i j : Fin (m + 1)) :
    orthonormalMatrix m A b i j = inner ℝ (b i) (A (b j)) := by
  simp [orthonormalMatrix, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]

theorem normalDerivative_inner_normal_zero (d : ℕ) (v : Ambient d → ℝ)
    (x a : Ambient d) (hg : gradient v x ≠ 0) :
    inner ℝ (normalMap d v x) (normalDerivative d v x a) = 0 := by
  have hn : ‖normalMap d v x‖ = 1 := unitGradient_norm_eq_one d _ hg
  rw [normalDerivative_apply, inner_smul_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hn]
  ring

theorem contactMatrix_first_row (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (hg : gradient v x ≠ 0) (r : ℝ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) (j : Fin (m + 1)) :
    orthonormalMatrix m (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) b 0 j =
      if j = 0 then 1 else 0 := by
  rw [orthonormalMatrix_apply]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, _root_.smul_apply]
  rw [inner_sub_right, inner_smul_right, hb, normalDerivative_inner_normal_zero (m + 1) v x (b j) hg]
  simp only [mul_zero, sub_zero]
  rw [← hb]
  simpa only [eq_comm] using (orthonormal_iff_ite.mp b.orthonormal) 0 j

theorem contactMatrix_tangent_block (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0) (r : ℝ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) :
    (orthonormalMatrix m (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) b).submatrix
      Fin.succ Fin.succ = 1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b := by
  have hW : energyWeight v x ≠ 0 := (pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hg)).ne'
  have hG : ‖gradient v x‖ ≠ 0 := (norm_pos_iff.mpr hg).ne'
  ext i j
  have hbi : inner ℝ (b i.succ) (normalMap (m + 1) v x) = 0 := by
    rw [← hb]
    simpa using (orthonormal_iff_ite.mp b.orthonormal) i.succ 0
  have hij : inner ℝ (b i.succ) (b j.succ) = if i = j then 1 else 0 := by
    simpa using (orthonormal_iff_ite.mp b.orthonormal) i.succ j.succ
  simp only [Matrix.submatrix_apply, orthonormalMatrix_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, _root_.smul_apply, inner_sub_right, inner_smul_right]
  rw [normalDerivative_apply]
  simp only [inner_smul_right, inner_sub_right, hbi, mul_zero, sub_zero, hij]
  simp only [normalizedTangentMatrix, tangentHessianMatrix, normalizedRadius, Matrix.sub_apply,
    Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hW, hG]
  <;> ring

theorem det_eq_tangent_det_of_first_row (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ j, A 0 j = if j = 0 then 1 else 0) :
    A.det = (A.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  have heq : (∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) * A 0 j *
      (A.submatrix Fin.succ j.succAbove).det) =
      ∑ j : Fin (m + 1), if j = 0 then (A.submatrix Fin.succ Fin.succ).det else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hz : j = 0
    · subst j
      simp [hrow]
    · simp [hrow, hz]
  rw [heq]
  simp

theorem contactJacobian_eq_normalized_tangent_det (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0) (r : ℝ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) :
    contactJacobian (m + 1) v r x =
      Matrix.det (1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b) := by
  let A := ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x
  change LinearMap.det A.toLinearMap = _
  rw [← LinearMap.det_toMatrix b.toBasis A.toLinearMap]
  change (orthonormalMatrix m A b).det = _
  rw [det_eq_tangent_det_of_first_row m _ (contactMatrix_first_row m v x hg r b hb)]
  rw [contactMatrix_tangent_block m v x hpos hg r b hb]

end HarmonicMeasure.Contact


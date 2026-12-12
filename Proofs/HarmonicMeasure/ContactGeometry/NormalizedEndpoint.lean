module

public import HarmonicMeasure.ContactGeometry.ContactDeterminant
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section


/-! Genuine positive-semidefinite normalized tangent endpoint, deduced from
actual sphere second variation rather than assumed in the geometry. -/
noncomputable section
open MeasureTheory Set Filter Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

def tangentVector (m : ℕ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (q : Fin m → ℝ) : Ambient (m + 1) :=
  ∑ i : Fin m, q i • b i.succ

theorem tangentVector_orthogonal (m : ℕ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (q : Fin m → ℝ) :
    inner ℝ (b 0) (tangentVector m b q) = 0 := by
  unfold tangentVector
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [inner_smul_right]
  have h := (orthonormal_iff_ite.mp b.orthonormal) 0 i.succ
  have hne : (0 : Fin (m + 1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i)
  rw [if_neg hne] at h
  rw [h, mul_zero]

theorem tangentVector_norm_sq (m : ℕ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (q : Fin m → ℝ) :
    ‖tangentVector m b q‖ ^ 2 = ∑ i : Fin m, q i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  unfold tangentVector
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  have hON (i j : Fin m) : inner ℝ (b i.succ) (b j.succ) = if i = j then 1 else 0 := by
    simpa using (orthonormal_iff_ite.mp b.orthonormal) i.succ j.succ
  simp only [hON]
  simp [mul_ite, mul_assoc, pow_two]

theorem tangentVector_hessian_quadratic (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (q : Fin m → ℝ) :
    inner ℝ (tangentVector m b q) (rawHessian v x (tangentVector m b q)) =
      q ⬝ᵥ (tangentHessianMatrix m v x b *ᵥ q) := by
  simp only [tangentVector, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply, star_trivial, dotProduct, Matrix.mulVec, tangentHessianMatrix]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem tangent_quadratic_shift (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (q : Fin m → ℝ) (c : ℝ) :
    q ⬝ᵥ ((1 - c • tangentHessianMatrix m v x b) *ᵥ q) =
      ‖tangentVector m b q‖ ^ 2 - c * inner ℝ (tangentVector m b q) (rawHessian v x (tangentVector m b q)) := by
  rw [tangentVector_norm_sq, tangentVector_hessian_quadratic]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
  congr 1
  simp [dotProduct, pow_two]

theorem normalized_shift_eq (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0)
    (r : ℝ) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) :
    1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b =
      1 - (r / ‖gradient v x‖) • tangentHessianMatrix m v x b := by
  have hW : energyWeight v x ≠ 0 := (pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hg)).ne'
  have hG : ‖gradient v x‖ ≠ 0 := (norm_pos_iff.mpr hg).ne'
  ext i j
  simp only [normalizedRadius, normalizedTangentMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [hW, hG]
  <;> ring

theorem actual_normalized_endpoint_posSemidef (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0)
    (r : ℝ) (hC : r ∈ contactRadii (m + 1) v x) (htrace : ∀ z, 0 < hessianTrace v z)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) :
    (1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · have hT : (normalizedTangentMatrix m v x b)ᴴ = normalizedTangentMatrix m v x b :=
      normalizedTangentMatrix_isHermitian m v hv x b
    change (1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b)ᴴ = _
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, star_trivial, hT]
  · intro q
    simp only [star_trivial]
    rw [normalized_shift_eq m v x hpos hg r b, tangent_quadratic_shift]
    have hOrth : inner ℝ (normalMap (m + 1) v x) (tangentVector m b q) = 0 := by
      rw [← hb]
      exact tangentVector_orthogonal m b q
    have hBound := maximizer_tangent_hessian_bound (m + 1) (by omega) v hv r hC.1
      (x - r • unitGradient (gradient v x)) x hC.2.1 hC.2.2 (fun z _ => htrace z)
      (tangentVector m b q) hOrth
    have hG : 0 < ‖gradient v x‖ := norm_pos_iff.mpr hg
    by_contra hn
    have hneg : ‖tangentVector m b q‖ ^ 2 - r / ‖gradient v x‖ *
        inner ℝ (tangentVector m b q) (rawHessian v x (tangentVector m b q)) < 0 := lt_of_not_ge hn
    have hmul := mul_neg_of_pos_of_neg hG hneg
    have heq : ‖gradient v x‖ * (‖tangentVector m b q‖ ^ 2 - r / ‖gradient v x‖ *
        inner ℝ (tangentVector m b q) (rawHessian v x (tangentVector m b q))) =
        ‖gradient v x‖ * ‖tangentVector m b q‖ ^ 2 - r *
          inner ℝ (tangentVector m b q) (rawHessian v x (tangentVector m b q)) := by
      field_simp [hG.ne']
      <;> ring
    rw [heq] at hmul
    linarith

end HarmonicMeasure.Contact


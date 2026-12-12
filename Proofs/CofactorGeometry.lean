module

public import CofactorLinearSystem

@[expose] public section


/-! Actual geometric mixed Hessian/cofactor identity. The displayed linear
contact equation is exactly what differentiating a genuine contact branch
produces; the later branch construction discharges it, rather than assuming
the desired normalized mixed formula.
-/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators

namespace HarmonicMeasure.Contact

def tangentCoordinates (m : ℕ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (a : Ambient (m + 1)) : Fin m → ℝ :=
  fun i => inner ℝ (b i.succ) a

theorem adapted_vector_expansion (m : ℕ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1))) (a : Ambient (m + 1)) :
    a = inner ℝ (b 0) a • b 0 + tangentVector m b (tangentCoordinates m b a) := by
  have h := b.toBasis.sum_repr a
  rw [Fin.sum_univ_succ] at h
  simpa [tangentVector, tangentCoordinates, b.coe_toBasis_repr_apply, b.repr_apply_apply] using h.symm

theorem normalDerivative_inner_tangent (d : ℕ) (v : Ambient d → ℝ)
    (x a e : Ambient d) (he : inner ℝ e (normalMap d v x) = 0) :
    inner ℝ e (normalDerivative d v x a) = ‖gradient v x‖⁻¹ * inner ℝ e (rawHessian v x a) := by
  rw [normalDerivative_apply, inner_smul_right, inner_sub_right, inner_smul_right, he, mul_zero, sub_zero]

theorem contactDerivative_normal_coefficient (d : ℕ) (v : Ambient d → ℝ)
    (x a : Ambient d) (hg : gradient v x ≠ 0) (r : ℝ)
    (hEq : (ContinuousLinearMap.id ℝ (Ambient d) - r • normalDerivative d v x) a = normalMap d v x) :
    inner ℝ (normalMap d v x) a = 1 := by
  have hn : ‖normalMap d v x‖ = 1 := unitGradient_norm_eq_one d (gradient v x) hg
  have h := congrArg (fun w : Ambient d => inner ℝ (normalMap d v x) w) hEq
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
    inner_sub_right, inner_smul_right] at h
  rw [normalDerivative_inner_normal_zero d v x a hg, real_inner_self_eq_norm_sq, hn] at h
  simpa using h

theorem adapted_hessian_tangent_expansion (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x a : Ambient (m + 1)) (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) (hN : inner ℝ (normalMap (m + 1) v x) a = 1) (i : Fin m) :
    inner ℝ (b i.succ) (rawHessian v x a) =
      inner ℝ (b i.succ) (rawHessian v x (normalMap (m + 1) v x)) +
        (tangentHessianMatrix m v x b *ᵥ tangentCoordinates m b a) i := by
  have hDec := adapted_vector_expansion m b a
  rw [hb, hN, one_smul] at hDec
  have hH := congrArg (rawHessian v x) hDec
  rw [map_add] at hH
  rw [hH, inner_add_right]
  congr 1
  simp only [tangentVector, map_sum, map_smul, inner_sum, inner_smul_right,
    Matrix.mulVec, dotProduct, tangentHessianMatrix]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem adapted_hessian_normal_normalized (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x a : Ambient (m + 1))
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x) (hN : inner ℝ (normalMap (m + 1) v x) a = 1) :
    inner ℝ (normalMap (m + 1) v x) (rawHessian v x a) / energyWeight v x =
      normalizedNormalCurvature m v x + normalizedMixedVector m v x b ⬝ᵥ tangentCoordinates m b a := by
  have hDec := adapted_vector_expansion m b a
  rw [hb, hN, one_smul] at hDec
  have hH := congrArg (rawHessian v x) hDec
  rw [map_add] at hH
  rw [hH, inner_add_right, add_div]
  change _ = inner ℝ (normalMap (m + 1) v x) (rawHessian v x (normalMap (m + 1) v x)) /
      energyWeight v x + _
  congr 1
  simp only [tangentVector, map_sum, map_smul, inner_sum, inner_smul_right,
    normalizedMixedVector, dotProduct]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [rawHessian_symmetric (m + 1) v hv x (normalMap (m + 1) v x) (b i.succ)]
  ring

theorem contactDerivative_tangent_system (m : ℕ) (v : Ambient (m + 1) → ℝ)
    (x a : Ambient (m + 1)) (hpos : 0 < v x) (hg : gradient v x ≠ 0) (r : ℝ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x)
    (hEq : (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) a =
      normalMap (m + 1) v x) :
    (1 - normalizedRadius m v r x • normalizedTangentMatrix m v x b) *ᵥ tangentCoordinates m b a =
      normalizedRadius m v r x • normalizedMixedVector m v x b := by
  have hN := contactDerivative_normal_coefficient (m + 1) v x a hg r hEq
  have hW : energyWeight v x ≠ 0 := (pointWeight_pos (v x) (gradient v x) hpos (norm_pos_iff.mpr hg)).ne'
  have hG : ‖gradient v x‖ ≠ 0 := (norm_pos_iff.mpr hg).ne'
  rw [normalized_shift_eq m v x hpos hg r b]
  funext i
  have hOrth : inner ℝ (b i.succ) (normalMap (m + 1) v x) = 0 := by
    rw [← hb]
    simpa using (orthonormal_iff_ite.mp b.orthonormal) i.succ 0
  have h := congrArg (fun w : Ambient (m + 1) => inner ℝ (b i.succ) w) hEq
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
    inner_sub_right, inner_smul_right, hOrth] at h
  rw [normalDerivative_inner_tangent (m + 1) v x a (b i.succ) hOrth,
    adapted_hessian_tangent_expansion m v x a b hb hN i] at h
  field_simp [hG] at h
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, normalizedRadius, normalizedMixedVector]
  change tangentCoordinates m b a i - r / ‖gradient v x‖ *
      (tangentHessianMatrix m v x b *ᵥ tangentCoordinates m b a) i =
      (r * energyWeight v x / ‖gradient v x‖) *
        (inner ℝ (b i.succ) (rawHessian v x (normalMap (m + 1) v x)) / energyWeight v x)
  field_simp [hW, hG]
  change inner ℝ (b i.succ) a * ‖gradient v x‖ - r *
      (tangentHessianMatrix m v x b *ᵥ tangentCoordinates m b a) i =
      r * inner ℝ (b i.succ) (rawHessian v x (normalMap (m + 1) v x))
  nlinarith

theorem actual_mixedJacobian_of_contactDerivative_equation (m : ℕ)
    (v : Ambient (m + 1) → ℝ) (hv : ContDiff ℝ ∞ v) (x a : Ambient (m + 1))
    (hpos : 0 < v x) (hg : gradient v x ≠ 0) (r : ℝ)
    (b : OrthonormalBasis (Fin (m + 1)) ℝ (Ambient (m + 1)))
    (hb : b 0 = normalMap (m + 1) v x)
    (hEq : (ContinuousLinearMap.id ℝ (Ambient (m + 1)) - r • normalDerivative (m + 1) v x) a =
      normalMap (m + 1) v x) :
    contactJacobian (m + 1) v r x *
      (inner ℝ (normalMap (m + 1) v x) (rawHessian v x a) / energyWeight v x) =
      mixedJacobian (normalizedTangentMatrix m v x b) (normalizedMixedVector m v x b)
        (normalizedNormalCurvature m v x) (normalizedRadius m v r x) := by
  have hN := contactDerivative_normal_coefficient (m + 1) v x a hg r hEq
  have hSystem := contactDerivative_tangent_system m v x a hpos hg r b hb hEq
  have h := mixedJacobian_of_linear_system (normalizedTangentMatrix m v x b)
    (normalizedMixedVector m v x b) (tangentCoordinates m b a)
    (normalizedNormalCurvature m v x) (normalizedRadius m v r x) hSystem
  rw [← adapted_hessian_normal_normalized m v hv x a b hb hN,
    ← contactJacobian_eq_normalized_tangent_det m v x hpos hg r b hb] at h
  exact h

end HarmonicMeasure.Contact


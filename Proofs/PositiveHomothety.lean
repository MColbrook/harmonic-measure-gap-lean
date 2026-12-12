module

public import NewtonianSimilarityProbability

@[expose] public section


/-! The literal positive Euclidean homothety as an actual homeomorphism,
with its exact scaled-distance equation. This supplies geometric maps for
the proved energy, capacity and equilibrium-probability transport laws.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Potential

def positiveHomothety (d : ℕ) (c : Euclidean d) (r : NNReal) (hr : r≠0) :
    Euclidean d ≃ₜ Euclidean d where
  toFun := fun x => c+(r : ℝ)•x
  invFun := fun y => (r : ℝ)⁻¹•(y-c)
  left_inv := by
    intro x
    dsimp only
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr hr),one_smul]
  right_inv := by
    intro y
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ (NNReal.coe_ne_zero.mpr hr),one_smul]
    abel
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem positiveHomothety_apply (d : ℕ) (c : Euclidean d) (r : NNReal) (hr : r≠0)
    (x : Euclidean d) : positiveHomothety d c r hr x=c+(r : ℝ)•x := rfl

theorem positiveHomothety_edist (d : ℕ) (c : Euclidean d) (r : NNReal) (hr : r≠0)
    (x y : Euclidean d) :
    edist (positiveHomothety d c r hr x) (positiveHomothety d c r hr y)=(r : ENNReal)*edist x y := by
  have hdist : dist (positiveHomothety d c r hr x) (positiveHomothety d c r hr y)=
      (r : ℝ)*dist x y := by
    rw [dist_eq_norm,positiveHomothety_apply,positiveHomothety_apply,
      show (c+(r : ℝ)•x)-(c+(r : ℝ)•y)=(r : ℝ)•(x-y) by module,
      norm_smul,Real.norm_of_nonneg r.coe_nonneg]
    rfl
  rw [edist_dist,hdist,ENNReal.ofReal_mul r.coe_nonneg,edist_dist,ENNReal.ofReal_coe_nnreal]

theorem newtonianCapacityOn_image_positiveHomothety (d : ℕ) (c : Euclidean d)
    (r : NNReal) (hr : r≠0) (K : Set (Euclidean d)) :
    newtonianCapacityOn d ((positiveHomothety d c r hr) '' K)=
      (r : ENNReal)^(d-2)*newtonianCapacityOn d K :=
  newtonianCapacityOn_image_homeomorph_scaled d _ r hr (positiveHomothety_edist d c r hr) K

end HarmonicMeasure.Potential

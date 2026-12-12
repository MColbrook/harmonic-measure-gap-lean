module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# A positive extension of an obstacle flux functional

This is an independently developed functional-analytic lemma.  Its hypotheses
are checked for the actual variational flux in `EquilibriumFluxMeasure.lean`.
It does not assume the existence of a measure, a Newtonian representation,
or any potential-theoretic conclusion.

The extension uses Mathlib's kernel-checked `Module.Dual.exists_continuous_extension_of_le_seminorm`
(Hahn--Banach).  Positivity follows from norm attainment at a function taking
values in `[0,1]`, rather than from an assumed positive-extension axiom.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped ZeroAtInfty NNReal

namespace HarmonicMeasure.Potential

variable {X : Type*} [TopologicalSpace X]

lemma c0_norm_coe_le (f : C₀(X, ℝ)) (x : X) : ‖f x‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF x

lemma c0_norm_le {f : C₀(X, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x, ‖f x‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 hf

/-- Positivity of a bounded functional follows from norm attainment on a
positive contraction. This applies on noncompact spaces, where `C₀` has no unit. -/
theorem c0_functional_positive_of_norm_attainment
    (G : C₀(X, ℝ) →L[ℝ] ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hG : ‖G‖ ≤ M) (η : C₀(X, ℝ))
    (hη : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hmass : G η = M)
    (f : C₀(X, ℝ)) (hf : ∀ x, 0 ≤ f x) : 0 ≤ G f := by
  let A : ℝ := ‖f‖ + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hfn (x : X) : f x ≤ A := by
    have h := c0_norm_coe_le f x
    rw [Real.norm_eq_abs, abs_of_nonneg (hf x)] at h
    exact h.trans (by dsimp [A]; linarith)
  have hn : ‖η - A⁻¹ • f‖ ≤ 1 := by
    apply c0_norm_le zero_le_one
    intro x
    change ‖η x - A⁻¹ * f x‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hdiv : A⁻¹ * f x ≤ 1 := by
        rw [← div_eq_inv_mul]
        exact (div_le_one hA).2 (hfn x)
      linarith [(hη x).1]
    · have hdiv : 0 ≤ A⁻¹ * f x := mul_nonneg (inv_nonneg.mpr hA.le) (hf x)
      linarith [(hη x).2]
  have hbound : G (η - A⁻¹ • f) ≤ M := by
    calc
      G (η - A⁻¹ • f) ≤ ‖G (η - A⁻¹ • f)‖ := le_abs_self _
      _ ≤ ‖G‖ * ‖η - A⁻¹ • f‖ := G.le_opNorm _
      _ ≤ M * 1 := mul_le_mul hG hn (norm_nonneg _) hM
      _ = M := mul_one M
  rw [map_sub, map_smul, hmass] at hbound
  change M - A⁻¹ * G f ≤ M at hbound
  exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hA)).mp (by linarith : 0 ≤ A⁻¹ * G f)

/-- An obstacle-positive functional on a genuine subspace of `C₀` has a
positive bounded extension. The proof derives the sup-norm estimate from
positivity on the obstacle and then applies Hahn--Banach. -/
theorem exists_positive_c0_extension
    (S : Submodule ℝ C₀(X, ℝ)) (K : Set X) (T : S →ₗ[ℝ] ℝ)
    (η : S) (hη : ∀ x, 0 ≤ (η : C₀(X, ℝ)) x ∧ (η : C₀(X, ℝ)) x ≤ 1)
    (hone : ∀ x ∈ K, (η : C₀(X, ℝ)) x = 1)
    (hpos : ∀ f : S, (∀ x ∈ K, 0 ≤ (f : C₀(X, ℝ)) x) → 0 ≤ T f) :
    ∃ G : C₀(X, ℝ) →L[ℝ] ℝ,
      (∀ f : S, G f = T f) ∧ ‖G‖ ≤ T η ∧
      (∀ f : C₀(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ G f) := by
  have hM : 0 ≤ T η := hpos η (fun x _ => (hη x).1)
  have hbound (f : S) : ‖T f‖ ≤ T η * ‖f‖ := by
    have hplus := hpos (‖f‖ • η + f) (by
      intro x hx
      change 0 ≤ ‖f‖ * (η : C₀(X, ℝ)) x + (f : C₀(X, ℝ)) x
      rw [hone x hx]
      have h := c0_norm_coe_le (f : C₀(X, ℝ)) x
      rw [Real.norm_eq_abs] at h
      change |(f : C₀(X, ℝ)) x| ≤ ‖f‖ at h
      linarith [(abs_le.mp h).1])
    have hminus := hpos (‖f‖ • η + (-1 : ℝ) • f) (by
      intro x hx
      change 0 ≤ ‖f‖ * (η : C₀(X, ℝ)) x + (-1) * (f : C₀(X, ℝ)) x
      rw [hone x hx]
      have h := c0_norm_coe_le (f : C₀(X, ℝ)) x
      rw [Real.norm_eq_abs] at h
      change |(f : C₀(X, ℝ)) x| ≤ ‖f‖ at h
      linarith [(abs_le.mp h).2])
    rw [map_add, map_smul] at hplus
    rw [map_add, map_smul, map_smul] at hminus
    change 0 ≤ ‖f‖ * T η + T f at hplus
    change 0 ≤ ‖f‖ * T η + (-1) * T f at hminus
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith only [hplus, hminus]
  let N : ℝ≥0 := ⟨T η, hM⟩
  let P : Seminorm ℝ C₀(X, ℝ) := N • normSeminorm ℝ C₀(X, ℝ)
  have hP (f : C₀(X, ℝ)) : P f = T η * ‖f‖ := rfl
  have hPc : Continuous P := continuous_norm.const_smul N
  obtain ⟨G, hagree, hGbound⟩ :=
    Module.Dual.exists_continuous_extension_of_le_seminorm S T hPc (by
      intro f
      rw [hP]
      exact hbound f)
  have hnorm : ‖G‖ ≤ T η := G.opNorm_le_bound hM (by
    intro f
    exact (hGbound f).trans_eq (hP f))
  refine ⟨G, hagree, hnorm, ?_⟩
  intro f hf
  exact c0_functional_positive_of_norm_attainment G (T η) hM
    hnorm η hη (hagree η) f hf

end HarmonicMeasure.Potential


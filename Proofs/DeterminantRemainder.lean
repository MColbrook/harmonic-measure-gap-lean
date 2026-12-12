module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic

@[expose] public section


/-! Uniform quadratic remainder for the literal determinant, from its exact
polynomial expansion. Coefficients are continuous functions of the spatial
parameter, so the bound is uniform on every compact parameter set. -/
noncomputable section
open Set Matrix Polynomial
open scoped Topology
namespace HarmonicMeasure.Analytic
set_option maxHeartbeats 800000

 theorem matrix_det_quadratic_remainder_uniform
    {X : Type*} [TopologicalSpace X] (n : ℕ)
    (M : X → Matrix (Fin n) (Fin n) ℝ) (hM : Continuous M)
    (K : Set X) (hK : IsCompact K) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈K,∀ u : ℝ,|u|≤1 →
      |(1+u • M x).det-1-(M x).trace*u|≤C*u^2 := by
  let A : Matrix (Fin n) (Fin n) C(X,ℝ) :=
    fun i j => ⟨fun x => M x i j,by fun_prop⟩
  let P : Polynomial C(X,ℝ) :=
    (Matrix.det (1+(Polynomial.X : Polynomial C(X,ℝ)) • A.map Polynomial.C)).divX.divX
  let ev (x : X) : C(X,ℝ) →+* ℝ :=
    { toFun := fun f => f x
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let Q : X × ℝ → ℝ := fun p => P.eval₂ (ev p.1) p.2
  have hQ : Continuous Q := by
    change Continuous (fun p : X × ℝ => P.eval₂ (ev p.1) p.2)
    simp only [Polynomial.eval₂_eq_sum,Polynomial.sum]
    apply continuous_finsetSum
    intro k hk
    exact ((P.coeff k).continuous.comp continuous_fst).mul (continuous_snd.pow k)
  obtain ⟨C0,hC0⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hQ.continuousOn
  refine ⟨max C0 0,le_max_right _ _,?_⟩
  intro x hx u hu
  have hu' : u∈Icc (-1 : ℝ) 1 := abs_le.mp hu
  have hBound : |Q (x,u)|≤max C0 0 := by
    exact (hC0 (x,u) ⟨hx,hu'⟩).trans (le_max_left _ _)
  have he := congrArg (ev x) (Matrix.det_one_add_smul (ContinuousMap.const X u) A)
  have hLeft : ev x (Matrix.det (1+ContinuousMap.const X u • A))=(1+u • M x).det := by
    rw [(ev x).map_det]
    congr 1
    ext i j
    change ((1+ContinuousMap.const X u • A) i j) x=(1+u • M x) i j
    by_cases hij : i=j <;> simp only [Matrix.add_apply,Matrix.one_apply,hij,ite_true,ite_false] <;> rfl
  have hTrace : ev x A.trace=(M x).trace := by
    change (ev x) (∑ i,A i i)=∑ i,M x i i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  have hEval : ev x (P.eval (ContinuousMap.const X u))=Q (x,u) := by
    simp only [Q,Polynomial.eval₂_eq_sum,Polynomial.eval_eq_sum,Polynomial.sum]
    simp only [map_sum,map_mul,map_pow]
    rfl
  rw [hLeft,map_add,map_add,map_one,map_mul,hTrace,map_mul,hEval,map_pow] at he
  change (1+u • M x).det=1+(M x).trace*u+Q (x,u)*u^2 at he
  rw [show (1+u • M x).det-1-(M x).trace*u=Q (x,u)*u^2 by linarith only [he],abs_mul,
    abs_of_nonneg (sq_nonneg u)]
  exact mul_le_mul_of_nonneg_right hBound (sq_nonneg u)

end HarmonicMeasure.Analytic

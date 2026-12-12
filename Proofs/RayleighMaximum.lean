module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

set_option backward.privateInPublic true


/-! A faithful largest-Rayleigh value, with its zero vector excluded.
Reuses Mathlib Rayleigh bounds and the finite-dimensional eigenvalue theorem
by Heather Macbeth and Frédéric Dupuis (Apache2.0). In particular this is not
a supremum that silently includes the zero vector and truncates negatives. -/
noncomputable section
open Filter Set InnerProductSpace
open scoped Topology
namespace HarmonicMeasure.Analytic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def largestRayleigh (T : E →L[ℝ] E) : ℝ :=
  ⨆ x : {x : E // x≠0},T.rayleighQuotient x

private instance nonemptyRayleighDomain [Nontrivial E] : Nonempty {x : E // x≠0} := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  exact ⟨⟨x,hx⟩⟩

theorem rayleigh_range_bddAbove (T : E →L[ℝ] E) :
    BddAbove (Set.range (fun x : {x : E // x≠0} => T.rayleighQuotient x)) := by
  refine ⟨‖T‖,?_⟩
  rintro r ⟨x,rfl⟩
  exact (le_abs_self _).trans (T.rayleighQuotient_le_norm x)

theorem rayleigh_le_largest [Nontrivial E] (T : E →L[ℝ] E) (x : E) (hx : x≠0) :
    T.rayleighQuotient x≤largestRayleigh T :=
  le_ciSup (rayleigh_range_bddAbove T) (⟨x,hx⟩ : {x : E // x≠0})

theorem largestRayleigh_le_norm [Nontrivial E] (T : E →L[ℝ] E) : largestRayleigh T≤‖T‖ := by
  apply ciSup_le
  intro x
  exact (le_abs_self _).trans (T.rayleighQuotient_le_norm x)

theorem abs_largestRayleigh_le_norm [Nontrivial E] (T : E →L[ℝ] E) : |largestRayleigh T|≤‖T‖ := by
  obtain ⟨x,hx⟩ := exists_ne (0 : E)
  apply abs_le.mpr
  refine ⟨?_,largestRayleigh_le_norm T⟩
  exact (abs_le.mp (T.rayleighQuotient_le_norm x)).1.trans (rayleigh_le_largest T x hx)

theorem largestRayleigh_le_iff [Nontrivial E] (T : E →L[ℝ] E) (a : ℝ) :
    largestRayleigh T≤a ↔ ∀ x : E,inner ℝ x (T x)≤a*‖x‖^2 := by
  constructor
  · intro h x
    by_cases hx : x=0
    · simp [hx]
    have hp : 0<‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hq := (rayleigh_le_largest T x hx).trans h
    change inner ℝ (T x) x/‖x‖^2≤a at hq
    have hh := (div_le_iff₀ hp).mp hq
    simpa only [real_inner_comm] using hh
  · intro h
    apply ciSup_le
    intro x
    change inner ℝ (T x) x/‖(x : E)‖^2≤a
    apply (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr x.2))).mpr
    simpa only [real_inner_comm] using h x

theorem largestRayleigh_sub_le_norm [Nontrivial E] (T S : E →L[ℝ] E) :
    largestRayleigh T-largestRayleigh S≤‖T-S‖ := by
  have htop : largestRayleigh T≤largestRayleigh S+‖T-S‖ := by
    apply ciSup_le
    intro x
    have heq : (T-S).rayleighQuotient x=T.rayleighQuotient x-S.rayleighQuotient x := by
      simp only [sub_eq_add_neg,ContinuousLinearMap.rayleighQuotient_add,
        ContinuousLinearMap.rayleighQuotient_neg_apply]
    have hb := (le_abs_self _).trans ((T-S).rayleighQuotient_le_norm x)
    rw [heq] at hb
    have hs := rayleigh_le_largest S x x.2
    linarith
  linarith

theorem largestRayleigh_lipschitz [Nontrivial E] : LipschitzWith 1 (largestRayleigh (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro T S
  have ht := largestRayleigh_sub_le_norm T S
  have hs := largestRayleigh_sub_le_norm S T
  rw [norm_sub_rev] at hs
  simp only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  exact abs_le.mpr ⟨by linarith,ht⟩

theorem largestRayleigh_hasEigenvalue [FiniteDimensional ℝ E] [Nontrivial E]
    (T : E →L[ℝ] E) (hT : T.toLinearMap.IsSymmetric) :
    Module.End.HasEigenvalue T.toLinearMap (largestRayleigh T) := by
  simpa [largestRayleigh,ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply] using hT.hasEigenvalue_iSup_of_finiteDimensional

end HarmonicMeasure.Analytic

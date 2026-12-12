module

public import HarmonicMeasure.ContactDeterminant

@[expose] public section


noncomputable section
open Set
open scoped BigOperators

namespace HarmonicMeasure.Contact

def logJacobianRatio {m : ℕ} (eigenvalues : Fin m → ℝ) (h z : ℝ) : ℝ :=
  (∑ i, Real.log (1-z*eigenvalues i)) -
    (m : ℝ)*Real.log (1+h*z/(m : ℝ))

def jacobianRatio {m : ℕ} (eigenvalues : Fin m → ℝ) (h z : ℝ) : ℝ :=
  (∏ i, (1-z*eigenvalues i))/(1+h*z/(m : ℝ))^m

theorem logJacobianRatio_hasDerivAt {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h z : ℝ)
    (htrace : (∑ i, eigenvalues i) = -h) (hcontact : ∀ i, 0<1-z*eigenvalues i) :
    HasDerivAt (logJacobianRatio eigenvalues h)
      (-(∑ i, eigenvalues i/(1-z*eigenvalues i))-h/(1+h*z/(m : ℝ))) z := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hbase := comparison_factor_positive hm eigenvalues h z htrace hcontact
  have hi (i : Fin m) : HasDerivAt (fun w : ℝ => Real.log (1-w*eigenvalues i))
      (-eigenvalues i/(1-z*eigenvalues i)) z := by
    simpa using (((hasDerivAt_id z).mul_const (eigenvalues i)).const_sub 1).log
      (hcontact i).ne'
  have hs : HasDerivAt (fun w : ℝ => ∑ i : Fin m, Real.log (1-w*eigenvalues i))
      (∑ i : Fin m, -eigenvalues i/(1-z*eigenvalues i)) z :=
    HasDerivAt.fun_sum (fun i _ => hi i)
  have hb : HasDerivAt (fun w : ℝ => 1+h*w/(m : ℝ)) (h/(m : ℝ)) z := by
    convert! (((hasDerivAt_id z).const_mul h).div_const (m : ℝ)).const_add 1 using 1 <;> first | (funext w; dsimp; ring) | ring
  have hc : HasDerivAt (fun w : ℝ => (m : ℝ)*Real.log (1+h*w/(m : ℝ)))
      (h/(1+h*z/(m : ℝ))) z := by
    convert (hb.log hbase.ne').const_mul (m : ℝ) using 1
    field_simp [hm0, hbase.ne']
    <;> ring
  convert! hs.sub hc using 1 <;>
    simp only [logJacobianRatio, Pi.sub_apply, neg_div, Finset.sum_neg_distrib]

theorem logJacobianRatio_antitoneOn {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h : ℝ) (htrace : (∑ i, eigenvalues i) = -h)
    (D : Set ℝ) (hD : Convex ℝ D) (hnonneg : ∀ z ∈ D, 0≤z)
    (hcontact : ∀ z ∈ D, ∀ i, 0<1-z*eigenvalues i) :
    AntitoneOn (logJacobianRatio eigenvalues h) D := by
  have hd (z : ℝ) (hz : z ∈ D) :=
    logJacobianRatio_hasDerivAt hm eigenvalues h z htrace (hcontact z hz)
  have hcont : ContinuousOn (logJacobianRatio eigenvalues h) D :=
    fun z hz => (hd z hz).continuousAt.continuousWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD hcont
    (f' := fun z => -(∑ i, eigenvalues i/(1-z*eigenvalues i))-h/(1+h*z/(m : ℝ)))
  · intro z hz
    exact (hd z (interior_subset hz)).hasDerivWithinAt
  · intro z hz
    exact sub_nonpos.mpr (spectral_log_derivative_bound hm eigenvalues h z
      (hnonneg z (interior_subset hz)) htrace (hcontact z (interior_subset hz)))

theorem jacobianRatio_eq_exp {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h z : ℝ)
    (htrace : (∑ i, eigenvalues i) = -h) (hcontact : ∀ i, 0<1-z*eigenvalues i) :
    jacobianRatio eigenvalues h z = Real.exp (logJacobianRatio eigenvalues h z) := by
  have hJ : 0<∏ i : Fin m, (1-z*eigenvalues i) :=
    Finset.prod_pos (fun i _ => hcontact i)
  have hC : 0<(1+h*z/(m : ℝ))^m :=
    pow_pos (comparison_factor_positive hm eigenvalues h z htrace hcontact) _
  calc
    jacobianRatio eigenvalues h z = Real.exp (Real.log (jacobianRatio eigenvalues h z)) :=
      (Real.exp_log (div_pos hJ hC)).symm
    _ = _ := by
      congr 1
      dsimp [jacobianRatio, logJacobianRatio]
      rw [Real.log_div hJ.ne' hC.ne', Real.log_prod (fun i _ => (hcontact i).ne'),
        Real.log_pow]

/-- The actual product determinant ratio is antitone; no ratio assumption is used. -/
theorem jacobianRatio_antitoneOn {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h : ℝ) (htrace : (∑ i, eigenvalues i) = -h)
    (D : Set ℝ) (hD : Convex ℝ D) (hnonneg : ∀ z ∈ D, 0≤z)
    (hcontact : ∀ z ∈ D, ∀ i, 0<1-z*eigenvalues i) :
    AntitoneOn (jacobianRatio eigenvalues h) D := by
  have ha := logJacobianRatio_antitoneOn hm eigenvalues h htrace D hD hnonneg hcontact
  intro x hx y hy hxy
  rw [jacobianRatio_eq_exp hm eigenvalues h y htrace (hcontact y hy),
    jacobianRatio_eq_exp hm eigenvalues h x htrace (hcontact x hx)]
  exact Real.exp_le_exp.mpr (ha hx hy hxy)

theorem jacobianRatio_at_zero {m : ℕ} (eigenvalues : Fin m → ℝ) (h : ℝ) :
    jacobianRatio eigenvalues h 0 = 1 := by simp [jacobianRatio]

theorem jacobianRatio_bounds {m : ℕ} (hm : 1≤m)
    (eigenvalues : Fin m → ℝ) (h X : ℝ) (hX : 0<X)
    (htrace : (∑ i, eigenvalues i) = -h)
    (hcontact : ∀ z ∈ Ico (0 : ℝ) X, ∀ i, 0<1-z*eigenvalues i)
    (z : ℝ) (hz : z ∈ Ico (0 : ℝ) X) :
    0<jacobianRatio eigenvalues h z ∧ jacobianRatio eigenvalues h z ≤ 1 := by
  constructor
  · rw [jacobianRatio_eq_exp hm eigenvalues h z htrace (hcontact z hz)]
    exact Real.exp_pos _
  · have ha := jacobianRatio_antitoneOn hm eigenvalues h htrace (Ico (0 : ℝ) X)
      (convex_Ico 0 X) (fun _ hx => hx.1) hcontact
    simpa only [jacobianRatio_at_zero] using ha (show 0 ∈ Ico (0 : ℝ) X from ⟨le_rfl, hX⟩) hz hz.1


end HarmonicMeasure.Contact

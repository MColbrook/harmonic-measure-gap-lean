module

public import RadialCoefficientBound
public import CutoffTransitionGeometry

@[expose] public section


/-! Uniform normalized contact coefficients are derived from natural
pointwise C2 bounds: v>0, v<=P, |grad v|>=b>0 and |Hess v|<=H.
The final radial constant is chosen before the function v and point x. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace BigOperators
namespace HarmonicMeasure.Contact

theorem hessian_inner_abs_le (d : ℕ) (H : Ambient d →L[ℝ] Ambient d)
    (a b : Ambient d) (ha : ‖a‖≤1) (hb : ‖b‖≤1) : |inner ℝ a (H b)|≤‖H‖ := by
  calc
    _≤‖a‖*‖H b‖ := abs_real_inner_le_norm _ _
    _≤1*(‖H‖*1) := mul_le_mul ha ((H.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _=‖H‖ := by ring

theorem energyWeight_lower_of_gradient_lower (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d)
    (P b : ℝ) (hP : 0<P) (hb : 0<b) (hpos : 0<v x) (hPv : v x≤P)
    (hg : b≤‖gradient v x‖) : b^2/P≤energyWeight v x := by
  have hsq : b^2≤‖gradient v x‖^2 := sq_le_sq₀ hb.le (norm_nonneg _) |>.mpr hg
  exact (div_le_div_of_nonneg_right hsq hP.le).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) hpos hPv)

theorem energyWeight_upper_of_bounds (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d)
    (a M : ℝ) (ha : 0<a) (hM : 0≤M) (hva : a≤v x) (hg : ‖gradient v x‖≤M) :
    energyWeight v x≤M^2/a := by
  have hsq : ‖gradient v x‖^2≤M^2 := (sq_le_sq₀ (norm_nonneg _) hM).mpr hg
  exact (div_le_div_of_nonneg_right hsq (ha.le.trans hva)).trans
    (div_le_div_of_nonneg_left (sq_nonneg _) ha hva)

theorem actual_normalized_coefficients_bound (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (P b H : ℝ) (hP : 0<P) (hb : 0<b) (hH : 0≤H)
    (hpos : 0<v x) (hPv : v x≤P) (hg : b≤‖gradient v x‖) (hHess : ‖rawHessian v x‖≤H) :
    (∀ i j, |actualTangentMatrix m v x i j|≤H/(b^2/P)) ∧
      (∀ i, |actualMixedVector m v x i|≤H/(b^2/P)) ∧
      |normalizedNormalCurvature m v x|≤H/(b^2/P) := by
  have hq : 0<b^2/P := div_pos (sq_pos_of_pos hb) hP
  have hW := energyWeight_lower_of_gradient_lower (m+1) v x P b hP hb hpos hPv hg
  have hWpos : 0<energyWeight v x := hq.trans_le hW
  have hDiv (s : ℝ) (hs : |s|≤H) : |s/energyWeight v x|≤H/(b^2/P) := by
    rw [abs_div,abs_of_pos hWpos]
    exact (div_le_div_of_nonneg_right hs hWpos.le).trans
      (div_le_div_of_nonneg_left hH hq hW)
  refine ⟨?_,?_,?_⟩
  · intro i j
    change |(energyWeight v x)⁻¹*inner ℝ (selectedNormalFrame m v x i.succ)
      (rawHessian v x (selectedNormalFrame m v x j.succ))|≤_
    rw [mul_comm,←div_eq_mul_inv]
    apply hDiv
    exact (hessian_inner_abs_le (m+1) _ _ _
      (by rw [(selectedNormalFrame m v x).norm_eq_one])
      (by rw [(selectedNormalFrame m v x).norm_eq_one])).trans hHess
  · intro i
    apply hDiv
    exact (hessian_inner_abs_le (m+1) _ _ _
      (by rw [(selectedNormalFrame m v x).norm_eq_one])
      (normalMap_norm_le_one (m+1) v x)).trans hHess
  · exact hDiv _ ((normalSecond_abs_le _ _).trans hHess)

theorem uniform_actual_radialIntegrand_bound (m : ℕ) {G : ℝ → ℝ}
    (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε)
    (P b H : ℝ) (hP : 0<P) (hb : 0<b) (hH : 0≤H) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)),
      0<v x → v x≤P → b≤‖gradient v x‖ → ‖rawHessian v x‖≤H →
      ∀ z∈Icc (0 : ℝ) 2, |actualRadialIntegrand m v G ε x z|≤C := by
  obtain ⟨K,hK,hL,hD⟩ := fullCutoffWeight_global_control hG hε
  let B := max (H/(b^2/P)) (max ((2*G 2)/ε) (K : ℝ))
  obtain ⟨C,hC,hBound⟩ := radialIntegrand_uniform_coefficient_bound m B ε hε
  refine ⟨C,hC,?_⟩
  intro v x hpos hPv hg hHess z hz
  by_cases hzε : z<ε
  · have hj : actualRadialIntegrand m v G ε x z=0 :=
      radialIntegrand_fullCutoff_zero_below G hε hzε _ _
    rw [hj,abs_zero]
    exact hC
  · obtain ⟨hT,hu,hh⟩ := actual_normalized_coefficients_bound m v x P b H hP hb hH hpos hPv hg hHess
    exact hBound _ _ _ _ _ z (fun i j => (hT i j).trans (le_max_left _ _))
      (fun i => (hu i).trans (le_max_left _ _)) (hh.trans (le_max_left _ _))
      ((hL z).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((hD z).trans ((le_max_right _ _).trans (le_max_right _ _))) ⟨le_of_not_gt hzε,hz.2⟩

end HarmonicMeasure.Contact

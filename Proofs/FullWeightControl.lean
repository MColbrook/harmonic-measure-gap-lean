module

public import ContinuedWeightTail
public import BoundedLipschitzCalculus

@[expose] public section


/-! Global regularity and uniform value/derivative control for the literal
continued cutoff. These constants depend on the fixed epsilon, as permitted
in the source transition-region error. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace HarmonicMeasure.Contact

theorem fullCutoffWeight_global_control {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) :
    ∃ K : NNReal, LipschitzWith K (fullCutoffWeight G ε) ∧
      (∀ z : ℝ, |fullCutoffWeight G ε z|≤(2*G 2)/ε) ∧
      ∀ z : ℝ, |deriv (fullCutoffWeight G ε) z|≤(K : ℝ) := by
  obtain ⟨hMono,hBound,L,hL,hLip⟩ := fullCutoffGamma_properties hG hε
  let I := Ici ε
  let U := 2*G 2
  have hG2 : 0≤G 2 := hG.nonnegative 2 (by norm_num)
  have hU : 0≤U := by dsimp [U];positivity
  have hΓ : ∀ z∈I, 0≤fullCutoffGamma G ε z ∧ fullCutoffGamma G ε z≤U := by
    intro z hz
    exact hBound z (hε.le.trans hz)
  have hΓL : ∀ s∈I, ∀ t∈I, |fullCutoffGamma G ε s-fullCutoffGamma G ε t|≤L*|s-t| := by
    intro s hs t ht
    exact hLip s (hε.le.trans hs) t (hε.le.trans ht)
  have hId : ∀ z∈I, ε≤z := by intro z hz;exact hz
  have hIdL : ∀ s∈I, ∀ t∈I, |s-t|≤(1 : ℝ)*|s-t| := by intros;simp
  obtain ⟨hInv,hInvL⟩ := nonnegative_lipschitz_inv I (fun z : ℝ => z) ε 1 hε (by norm_num) hId hIdL
  obtain ⟨hProd,hProdL⟩ := nonnegative_lipschitz_product I (fullCutoffGamma G ε) (fun z : ℝ => z⁻¹)
    U ε⁻¹ L (1/ε^2) hU (by positivity) hL (by positivity) hΓ hInv hΓL hInvL
  have hEqProd (z : ℝ) (hz : z∈I) : fullCutoffGamma G ε z*z⁻¹=fullCutoffWeight G ε z := by
    have hz0 : z≠0 := (hε.trans_le hz).ne'
    unfold fullCutoffGamma
    field_simp [hz0]
  let C := U*(1/ε^2)+ε⁻¹*L
  have hC : 0≤C := by dsimp [C];positivity
  have hLocal : ∀ s∈I, ∀ t∈I, |fullCutoffWeight G ε s-fullCutoffWeight G ε t|≤C*|s-t| := by
    intro s hs t ht
    rw [←hEqProd s hs,←hEqProd t ht]
    exact hProdL s hs t ht
  have hClamp (z : ℝ) : fullCutoffWeight G ε z=fullCutoffWeight G ε (max z ε) := by
    by_cases hz : z≤ε
    · rw [max_eq_right hz,fullCutoffWeight_zero_of_le G hε hz,fullCutoffWeight_zero_of_le G hε le_rfl]
    · rw [max_eq_left (le_of_not_ge hz)]
  have hClampLip (x y : ℝ) : |max x ε-max y ε|≤|x-y| := by
    have hi : LipschitzWith 1 (fun z : ℝ => z) := LipschitzWith.id
    have hc : LipschitzWith 0 (fun _ : ℝ => ε) := LipschitzWith.of_dist_le_mul (by intro a b;simp)
    simpa [Real.dist_eq] using (hi.max hc).dist_le_mul x y
  have hGlobal : LipschitzWith ⟨C,hC⟩ (fullCutoffWeight G ε) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |fullCutoffWeight G ε x-fullCutoffWeight G ε y|≤C*|x-y|
    have hxI : max x ε∈I := by change ε≤max x ε;exact le_max_right _ _
    have hyI : max y ε∈I := by change ε≤max y ε;exact le_max_right _ _
    rw [hClamp x,hClamp y]
    exact (hLocal (max x ε) hxI (max y ε) hyI).trans
      (mul_le_mul_of_nonneg_left (hClampLip x y) hC)
  refine ⟨⟨C,hC⟩,hGlobal,?_,?_⟩
  · intro z
    by_cases hz : z≤ε
    · rw [fullCutoffWeight_zero_of_le G hε hz,abs_zero]
      exact div_nonneg hU hε.le
    · have hzi : z∈I := (lt_of_not_ge hz).le
      have h := hProd z hzi
      rw [hEqProd z hzi] at h
      rw [abs_of_nonneg h.1]
      exact h.2.trans_eq (by dsimp [U];ring)
  · intro z
    simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := z) hGlobal)

theorem fullCutoffWeight_absolutelyContinuous {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) (a b : ℝ) : AbsolutelyContinuousOnInterval (fullCutoffWeight G ε) a b := by
  obtain ⟨K,hK,_,_⟩ := fullCutoffWeight_global_control hG hε
  exact hK.lipschitzOnWith.absolutelyContinuousOnInterval

end HarmonicMeasure.Contact

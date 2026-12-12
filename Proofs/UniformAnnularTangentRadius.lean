module

public import ActualAnnularContactEndpoint
public import ContactRescaling
public import AnnularAllHeatBounds
public import AnnularHeatAffine
public import JetHessianBridge

@[expose] public section


/-!
Uniform tangent radii in Lemma 4.3. The factor κ is chosen before the heat scale and the word w. The tangent ball has radius κ times the contraction ratio of w.
-/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Contact
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_uniform_tangent_radius (hd : 3 ≤ d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    (β : ℝ) (hβ : 0<β) :
    ∃ L κ c : ℝ,0 ≤ L ∧ 0 < κ ∧ κ ≤ 1 ∧ 0 < c ∧ ∀ ρ : ℝ,0 < ρ →
      ∀w : List I,ρ<(S.wordRatio w : ℝ) → ∀y∈annularCore d S,
        β≤‖gradient (normalizedHeatVacancy d S ν w (ρ^2/(S.wordRatio w : ℝ)^2)) y‖ →
        let v := normalizedHeatVacancy d S ν [] (ρ^2)
        let x := S.wordMap w y
        ‖rawHessian v x‖≤L*energyWeight v x ∧
        ‖rawHessian v x‖/energyWeight v x≤L ∧
        c ≤ (S.wordRatio w : ℝ)*‖gradient v x‖/v x ∧
        (S.wordRatio w : ℝ)*κ ∈ contactRadii d v x ∧
        (S.wordRatio w : ℝ)*κ ≤ 1 := by
  classical
  have hInto' : ∀i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
    intro i x hx
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)
  obtain ⟨r0,B,hr0,hBpos,hBound⟩ := actual_annular_heat_uniform_local_C3 d S hd hHom hB hHalf
    hInto' ν hcap hE p hp hp1 hlower
  obtain ⟨κ,ε,hκ,hκ1,hε,hContact⟩ :=
    exists_uniform_normalized_contact_radius d (r0/4) β B (B+1)
      (by positivity) hβ hBpos.le (by positivity)
  let L : ℝ := B*(B+1)/β^2
  have hL : 0≤L := by dsimp [L];positivity
  refine ⟨L,κ,ε,hL,hκ,hκ1,hε,?_⟩
  intro ρ hρ w hρR y hy hgrad
  dsimp only
  let R : ℝ := S.wordRatio w
  let c : Euclidean d := S.wordMap w 0
  let α : ℝ := (S.codedMeasure ν).real (S.attractorCylinder w)/R^(d-2)
  let η : ℝ := ρ^2/R^2
  let u := normalizedHeatVacancy d S ν w η
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  have hR : 0 < R := by
    dsimp [R]
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  have hR1 : R≤1 := by
    dsimp [R]
    exact_mod_cast (S.wordRatio_le_max_pow w).trans (pow_le_one₀ (show (0 : ℝ≥0)≤S.maxRatio from bot_le) S.maxRatio_lt_one.le)
  have hη : 0 < η := div_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hR)
  have hη1 : η≤1 := (div_le_one (sq_pos_of_pos hR)).mpr
    ((sq_le_sq₀ hρ.le hR.le).mpr hρR.le)
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  have hα : 0 < α := div_pos (hMass w) (pow_pos hR _)
  have hu : ContDiff ℝ 2 u := (actual_normalized_heat_contDiff_three d S hd ν hcap hE w η hη).of_le (by norm_num)
  have hpos : 0<u y := actual_word_heat_positive d S hd hHom ν hcap hE w (hMass w) η hη y
  have hyU : y∈thickening (r0/2) (annularCore d S) :=
    self_subset_thickening (half_pos hr0) _ hy
  have hJets := nested_derivative_norms_le_of_iterated u y B (hBound w η hη hη1 y hyU)
  have hupper : u y≤B+1 := by
    have hh : u y≤B := (le_abs_self (u y)).trans (by simpa only [Real.norm_eq_abs] using hJets.1)
    linarith
  have hHess (z : Euclidean d) (hz : z∈closedBall y (r0/4)) : ‖rawHessian u z‖≤B := by
    have hzU : z∈thickening (r0/2) (annularCore d S) := by
      apply mem_thickening_iff.mpr
      refine ⟨y,hy,?_⟩
      exact (mem_closedBall.mp hz).trans_lt (by linarith)
    rw [rawHessian_norm_eq_nested d u z hu.contDiffAt]
    exact (nested_derivative_norms_le_of_iterated u z B (hBound w η hη hη1 z hzU)).2.2.1
  have hH : ‖rawHessian u y‖≤B := hHess y (mem_closedBall_self (by positivity))
  have hg : 0<‖gradient u y‖ := hβ.trans_le hgrad
  have hWu : 0<energyWeight u y := pointWeight_pos (u y) (gradient u y) hpos hg
  have hBudget : ‖rawHessian u y‖≤L*energyWeight u y := by
    change ‖rawHessian u y‖≤L*(‖gradient u y‖^2/u y)
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hpos).mpr
    have hCoeff : L*β^2=B*(B+1) := by dsimp [L];field_simp
    calc
      ‖rawHessian u y‖*u y≤B*(B+1) := mul_le_mul hH hupper hpos.le hBpos.le
      _ = L*β^2 := hCoeff.symm
      _ ≤ L*‖gradient u y‖^2 :=
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ hβ.le (norm_nonneg _)).mpr hgrad) hL
  have heq : v=annularRescale d u c R α :=
    actual_root_heat_eq_word_rescale d S hHom ν w (hMass w) ρ hρ
  have hx : S.wordMap w y=c+R•y := wordMap_homothety d S hHom w y
  have hpre : R⁻¹•(c+R•y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  have hHscale : ‖rawHessian v (S.wordMap w y)‖=(α/R^2)*‖rawHessian u y‖ := by
    rw [heq,hx,annularRescale_rawHessian d u hu,hpre,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hα (sq_pos_of_pos hR))]
  have hWscale : energyWeight v (S.wordMap w y)=(α/R^2)*energyWeight u y := by
    rw [heq,hx,annularRescale_energyWeight d u hu c _ R α hR hα,hpre]
  have hBudgetRoot : ‖rawHessian v (S.wordMap w y)‖≤L*energyWeight v (S.wordMap w y) := by
    rw [hHscale,hWscale]
    calc
      (α/R^2)*‖rawHessian u y‖≤(α/R^2)*(L*energyWeight u y) :=
        mul_le_mul_of_nonneg_left hBudget (div_pos hα (sq_pos_of_pos hR)).le
      _ = L*((α/R^2)*energyWeight u y) := by ring
  have hWroot : 0<energyWeight v (S.wordMap w y) := by
    rw [hWscale]
    exact mul_pos (div_pos hα (sq_pos_of_pos hR)) hWu
  obtain ⟨hContactκ,hEndpoint⟩ := hContact u hu y hpos hupper hgrad hHess
  have hcontactRoot : R*κ∈contactRadii d v (S.wordMap w y) := by
    rw [heq,hx]
    exact annularRescale_contact_radius d u hu c y R α κ hR hα hContactκ
  have hEndpointRoot : ε≤(R*κ)*‖gradient v (S.wordMap w y)‖/v (S.wordMap w y) := by
    rw [heq,hx,annularRescale_normalized_contact_radius d u hu c y R α κ hR hα hpos]
    exact hEndpoint
  have hvpos : 0<v (S.wordMap w y) := by
    rw [heq,hx,annularRescale_at_forward_point d u c y R α hR]
    exact mul_pos hα hpos
  have hNonneg : 0≤R*‖gradient v (S.wordMap w y)‖/v (S.wordMap w y) := by positivity
  have hRadiusRatio : ε≤R*‖gradient v (S.wordMap w y)‖/v (S.wordMap w y) := by
    calc
      ε ≤ (R*κ)*‖gradient v (S.wordMap w y)‖/v (S.wordMap w y) := hEndpointRoot
      _ = κ*(R*‖gradient v (S.wordMap w y)‖/v (S.wordMap w y)) := by ring
      _ ≤ 1*(R*‖gradient v (S.wordMap w y)‖/v (S.wordMap w y)) :=
        mul_le_mul_of_nonneg_right hκ1 hNonneg
      _ = _ := one_mul _
  refine ⟨hBudgetRoot,(div_le_iff₀ hWroot).mpr hBudgetRoot,hRadiusRatio,hcontactRoot,?_⟩
  exact (mul_le_mul_of_nonneg_left hκ1 hR.le).trans (by simpa only [mul_one] using hR1)

end HarmonicMeasure.Annular

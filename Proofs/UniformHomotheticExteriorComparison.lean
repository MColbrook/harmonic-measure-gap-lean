module

public import UniformHomotheticInnerComparison
public import BrownianScaledBoundaryComparison

@[expose] public section


/-! Actual exterior Borel-law comparison for an isolated homothetic target.
The genuine unbounded stopping theorem propagates the proved inner-sphere
comparison. No exit-finiteness, boundary comparison or cylinder-mass input
is assumed. Zero equilibrium mass landing sets remain included.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_uniform_homothetic_exterior_comparison (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ Q : ℝ,1≤Q ∧ ∀ (c : Ambient d) (r : NNReal) (hr : r≠0),
      let L := (positiveHomothety d c r hr) '' K
      ∀ (E : Set (Ambient d)) (hE : IsCompact E),L⊆E → E∩ball c (2*(r : ℝ))⊆L →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆L →
      ∀ x : Ambient d,x∉closedBall c (r : ℝ) →
        brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A ≤
          ENNReal.ofReal Q*(homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)) A*
            brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x L ∧
        (homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)) A*
            brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x L ≤
          ENNReal.ofReal Q*brownianExitLaw d Eᶜ hE.isClosed.isOpen_compl x A := by
  obtain ⟨Q,hQ,hInner⟩ := exists_uniform_homothetic_inner_comparison d hd K hK hHalf hcap
  refine ⟨Q,hQ,?_⟩
  intro c r hr
  dsimp only
  let e := positiveHomothety d c r hr
  let L := e '' K
  have hL : IsCompact L := hK.image e.continuous
  let π := homotheticEquilibriumProbability d hd K hK hcap c r hr
  have hrp : 0<(r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  have hLinside : L⊆closedBall c (r : ℝ) := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    rw [dist_eq_norm,positiveHomothety_apply,show c+(r : ℝ)•y-c=(r : ℝ)•y by abel,
      norm_smul,Real.norm_of_nonneg r.coe_nonneg]
    have hn := mem_closedBall_zero_iff.mp (hHalf hy)
    nlinarith
  have hLstrict : L⊆ball c (r : ℝ) := by
    rintro z ⟨y,hy,rfl⟩
    apply mem_ball.mpr
    rw [dist_eq_norm,positiveHomothety_apply,show c+(r : ℝ)•y-c=(r : ℝ)•y by abel,
      norm_smul,Real.norm_of_nonneg r.coe_nonneg]
    have hn := mem_closedBall_zero_iff.mp (hHalf hy)
    nlinarith
  intro E hE hLE hLocal A hA hAL x hx
  let U := Eᶜ
  have hU : IsOpen U := hE.isClosed.isOpen_compl
  let V := U∩(closedBall c (r : ℝ))ᶜ
  have hV : IsOpen V := hU.inter isClosed_closedBall.isOpen_compl
  have hAV : A⊆Vᶜ := fun z hz hzV => hzV.2 (hLinside (hAL hz))
  have hLV : L⊆Vᶜ := fun z hz hzV => hzV.2 (hLinside hz)
  have hNoL (z : Ambient d) (hz : z∈frontier V) : z∉L := by
    have hClosed : IsClosed (ball c (r : ℝ))ᶜ := isOpen_ball.isClosed_compl
    have hSub : V⊆(ball c (r : ℝ))ᶜ := fun y hy hball => hy.2 (ball_subset_closedBall hball)
    have hout : z∉ball c (r : ℝ) := closure_minimal hSub hClosed (frontier_subset_closure hz)
    exact fun h => hout (hLstrict h)
  have hBoundary (z : Ambient d) (hz : z∈frontier V) :
      brownianExitLaw d U hU z A≤ENNReal.ofReal Q*(π : Measure (Ambient d)) A*brownianExitLaw d U hU z L ∧
        (π : Measure (Ambient d)) A*brownianExitLaw d U hU z L≤ENNReal.ofReal Q*brownianExitLaw d U hU z A := by
    by_cases hzE : z∈E
    · have hnotA : z∉A := fun h => hNoL z hz (hAL h)
      rw [brownianExitLaw_apply_of_not_mem d U hU z (by simpa only [U,mem_compl_iff,not_not] using hzE) A hA,
        brownianExitLaw_apply_of_not_mem d U hU z (by simpa only [U,mem_compl_iff,not_not] using hzE) L hL.isClosed.measurableSet]
      simp only [hnotA,hNoL z hz,ite_false,mul_zero,le_refl,and_self]
    · have hNotV : z∉V := by
        have hn : z∉interior V := hz.2
        simpa only [hV.interior_eq] using hn
      have hclosed : z∈closedBall c (r : ℝ) := by
        by_contra hnc
        exact hNotV ⟨hzE,hnc⟩
      have hout : z∉ball c (r : ℝ) := by
        have hSub : V⊆(ball c (r : ℝ))ᶜ :=
          fun y hy hball => hy.2 (ball_subset_closedBall hball)
        exact closure_minimal hSub
          isOpen_ball.isClosed_compl (frontier_subset_closure hz)
      have hzS : z∈sphere c (r : ℝ) := mem_sphere.mpr
        (le_antisymm (mem_closedBall.mp hclosed) (not_lt.mp hout))
      have hi := hInner c r hr E hE hLE hLocal A hA hAL z hzS
      have hQt : (ENNReal.ofReal Q).toReal=Q := ENNReal.toReal_ofReal (by linarith)
      constructor
      · apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _))).mp
        simpa only [ENNReal.toReal_mul,hQt,hittingProbability,Measure.real_def] using hi.1
      · apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
        simpa only [ENNReal.toReal_mul,hQt,hittingProbability,Measure.real_def] using hi.2
  by_cases hxE : x∈E
  · have hnotL : x∉L := fun h => hx (hLinside h)
    have hnotA : x∉A := fun h => hnotL (hAL h)
    rw [brownianExitLaw_apply_of_not_mem d U hU x (by simpa only [U,mem_compl_iff,not_not] using hxE) A hA,
      brownianExitLaw_apply_of_not_mem d U hU x (by simpa only [U,mem_compl_iff,not_not] using hxE) L hL.isClosed.measurableSet]
    simp only [hnotA,hnotL,ite_false,mul_zero,le_refl,and_self]
  · have hxV : x∈V := ⟨hxE,hx⟩
    constructor
    · exact brownianExitLaw_boundary_comparison d U V hU hV inter_subset_left A L hA hL.isClosed.measurableSet
        hAV hLV (ENNReal.ofReal Q*(π : Measure (Ambient d)) A) (fun z hz => (hBoundary z hz).1) x hxV
    · exact brownianExitLaw_scaled_boundary_comparison d U V hU hV inter_subset_left L A hL.isClosed.measurableSet hA
        hLV hAV ((π : Measure (Ambient d)) A) (ENNReal.ofReal Q) (measure_ne_top _ _)
        (fun z hz => (hBoundary z hz).2) x hxV

end HarmonicMeasure.Heat

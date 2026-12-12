module

public import BrownianScaledBoundaryComparison

@[expose] public section


/-! Weighted Borel landing-law comparison propagated from the surrounding
sphere to its entire exterior by the genuine unbounded restart theorem. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction MeasureTheory Set Metric

theorem brownianExitLaw_exterior_weighted_comparison (d : ℕ)
    (E K : Set (Ambient d)) (hE : IsClosed E) (hK : IsCompact K)
    (R : ℝ) (hKball : K ⊆ ball (0 : Ambient d) R)
    (A : Set (Ambient d)) (hA : MeasurableSet A) (hAK : A ⊆ K)
    (a b : ℝ≥0∞) (ha : a ≠ ⊤)
    (hBound : ∀ y ∈ sphere (0 : Ambient d) R,
      a * brownianExitLaw d Eᶜ hE.isOpen_compl y K ≤ brownianExitLaw d Eᶜ hE.isOpen_compl y A ∧
      brownianExitLaw d Eᶜ hE.isOpen_compl y A ≤ b * brownianExitLaw d Eᶜ hE.isOpen_compl y K)
    (x : Ambient d) (hx : x ∉ closedBall (0 : Ambient d) R) :
    a * brownianExitLaw d Eᶜ hE.isOpen_compl x K ≤ brownianExitLaw d Eᶜ hE.isOpen_compl x A ∧
    brownianExitLaw d Eᶜ hE.isOpen_compl x A ≤ b * brownianExitLaw d Eᶜ hE.isOpen_compl x K := by
  let U := Eᶜ
  let V := U ∩ (closedBall (0 : Ambient d) R)ᶜ
  have hU : IsOpen U := hE.isOpen_compl
  have hV : IsOpen V := hU.inter isClosed_closedBall.isOpen_compl
  have hinside : K ⊆ closedBall (0 : Ambient d) R := hKball.trans ball_subset_closedBall
  have hAV : A ⊆ Vᶜ := fun z hz hzV => hzV.2 (hinside (hAK hz))
  have hKV : K ⊆ Vᶜ := fun z hz hzV => hzV.2 (hinside hz)
  have hNoK (z : Ambient d) (hz : z ∈ frontier V) : z ∉ K := by
    have hSub : V ⊆ (ball (0 : Ambient d) R)ᶜ := fun y hy hyB => hy.2 (ball_subset_closedBall hyB)
    have hout : z ∉ ball (0 : Ambient d) R := closure_minimal hSub isOpen_ball.isClosed_compl (frontier_subset_closure hz)
    exact fun hzK => hout (hKball hzK)
  have hBoundary (z : Ambient d) (hz : z ∈ frontier V) :
      a * brownianExitLaw d U hU z K ≤ brownianExitLaw d U hU z A ∧
      brownianExitLaw d U hU z A ≤ b * brownianExitLaw d U hU z K := by
    by_cases hzE : z ∈ E
    · have hnotA : z ∉ A := fun h => hNoK z hz (hAK h)
      rw [brownianExitLaw_apply_of_not_mem d U hU z (by simpa only [U, mem_compl_iff, not_not] using hzE) A hA,
        brownianExitLaw_apply_of_not_mem d U hU z (by simpa only [U, mem_compl_iff, not_not] using hzE) K hK.isClosed.measurableSet]
      simp only [hnotA, hNoK z hz, ite_false, mul_zero, le_refl, and_self]
    · have hNotV : z ∉ V := by simpa only [hV.interior_eq] using hz.2
      have hclosed : z ∈ closedBall (0 : Ambient d) R := by
        by_contra hnc
        exact hNotV ⟨hzE, hnc⟩
      have hSub : V ⊆ (ball (0 : Ambient d) R)ᶜ := fun y hy hyB => hy.2 (ball_subset_closedBall hyB)
      have hout : z ∉ ball (0 : Ambient d) R := closure_minimal hSub isOpen_ball.isClosed_compl (frontier_subset_closure hz)
      have hzS : z ∈ sphere (0 : Ambient d) R := mem_sphere.mpr
        (le_antisymm (mem_closedBall.mp hclosed) (not_lt.mp hout))
      exact hBound z hzS
  by_cases hxE : x ∈ E
  · have hxK : x ∉ K := fun h => hx (hinside h)
    have hxA : x ∉ A := fun h => hxK (hAK h)
    rw [brownianExitLaw_apply_of_not_mem d U hU x (by simpa only [U, mem_compl_iff, not_not] using hxE) A hA,
      brownianExitLaw_apply_of_not_mem d U hU x (by simpa only [U, mem_compl_iff, not_not] using hxE) K hK.isClosed.measurableSet]
    simp only [hxA, hxK, ite_false, mul_zero, le_refl, and_self]
  · have hxV : x ∈ V := ⟨hxE, hx⟩
    constructor
    · simpa only [one_mul] using brownianExitLaw_scaled_boundary_comparison d U V hU hV inter_subset_left
        K A hK.isClosed.measurableSet hA hKV hAV a 1 ha
        (fun z hz => by simpa only [one_mul] using (hBoundary z hz).1) x hxV
    · exact brownianExitLaw_boundary_comparison d U V hU hV inter_subset_left
        A K hA hK.isClosed.measurableSet hAV hKV b (fun z hz => (hBoundary z hz).2) x hxV

end HarmonicMeasure.Heat

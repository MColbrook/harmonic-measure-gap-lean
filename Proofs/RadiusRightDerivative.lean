module

public import HarmonicMeasure.Maximum.MaximumSemiconvex
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section


/-! The actual right derivative of Q: existence, semiconvex lower increments,
and nonnegativity. Right derivatives use Mathlib's Ioi convention and are
never replaced by classical derivatives at corner or jump points.
-/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace

namespace HarmonicMeasure.Contact

def radiusRightDerivative (d : ℕ) (v : Ambient d → ℝ) (y : Ambient d) (r : ℝ) : ℝ :=
  derivWithin (fun s : ℝ => ballMaximum d v s y) (Set.Ioi r) r

theorem ballMaximum_radius_monotoneOn (d : ℕ) (v : Ambient d → ℝ) (hv : Continuous v)
    (y : Ambient d) : MonotoneOn (fun r : ℝ => ballMaximum d v r y) (Set.Ici (0 : ℝ)) := by
  intro r hr R hR hrR
  obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv r hr y
  change ballMaximum d v r y ≤ ballMaximum d v R y
  rw [← heq]
  exact le_ballMaximum d v hv R hR y x (Metric.closedBall_subset_closedBall hrR hx)

theorem radiusRightDerivative_nonneg (d : ℕ) (v : Ambient d → ℝ) (hv : Continuous v)
    (y : Ambient d) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ radiusRightDerivative d v y r := by
  exact ((ballMaximum_radius_monotoneOn d v hv y).mono (by intro s hs; exact hr.trans hs.le)).derivWithin_nonneg

theorem rightDeriv_eq_corrected_sub (d : ℕ) (v : Ambient d → ℝ) (y : Ambient d)
    (M A B r : ℝ)
    (hC : ConvexOn ℝ (Set.Icc A B) (fun s => ballMaximum d v s y + M * s ^ 2))
    (hr : r ∈ interior (Set.Icc A B)) :
    HasDerivWithinAt (fun s : ℝ => ballMaximum d v s y)
      (derivWithin (fun s : ℝ => ballMaximum d v s y + M * s ^ 2) (Set.Ioi r) r - 2 * M * r)
      (Set.Ioi r) r ∧
    radiusRightDerivative d v y r =
      derivWithin (fun s : ℝ => ballMaximum d v s y + M * s ^ 2) (Set.Ioi r) r - 2 * M * r := by
  have hD := hC.hasDerivWithinAt_rightDeriv_of_mem_interior hr
  have hPoly : HasDerivAt (fun s : ℝ => M * s ^ 2) (2 * M * r) r := by
    convert ((hasDerivAt_id r).pow 2).const_mul M using 1 <;> simp <;> ring
  have hQ : HasDerivWithinAt (fun s : ℝ => ballMaximum d v s y)
      (derivWithin (fun s : ℝ => ballMaximum d v s y + M * s ^ 2) (Set.Ioi r) r - 2 * M * r)
      (Set.Ioi r) r := by
    convert! hD.sub hPoly.hasDerivWithinAt using 1
    funext s
    simp only [Pi.sub_apply]
    ring
  exact ⟨hQ, hQ.derivWithin (uniqueDiffWithinAt_Ioi r)⟩

theorem radiusRightDerivative_lower_increment (d : ℕ) (v : Ambient d → ℝ) (y : Ambient d)
    (M A B : ℝ)
    (hC : ConvexOn ℝ (Set.Icc A B) (fun s => ballMaximum d v s y + M * s ^ 2))
    (r₁ r₂ : ℝ) (hr₁ : r₁ ∈ interior (Set.Icc A B)) (hr₂ : r₂ ∈ interior (Set.Icc A B))
    (hrr : r₁ ≤ r₂) :
    radiusRightDerivative d v y r₂ - radiusRightDerivative d v y r₁ ≥ -2 * M * (r₂ - r₁) := by
  have hMono := hC.monotoneOn_rightDeriv hr₁ hr₂ hrr
  rw [(rightDeriv_eq_corrected_sub d v y M A B r₁ hC hr₁).2,
    (rightDeriv_eq_corrected_sub d v y M A B r₂ hC hr₂).2]
  linarith

theorem actual_rightDeriv_exists_and_lower_increment (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (y : Ambient d) (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      (∀ r ∈ Set.Icc A B, HasDerivWithinAt (fun s : ℝ => ballMaximum d v s y)
        (radiusRightDerivative d v y r) (Set.Ioi r) r) ∧
      ∀ r₁ ∈ Set.Icc A B, ∀ r₂ ∈ Set.Icc A B, r₁ ≤ r₂ →
        radiusRightDerivative d v y r₂ - radiusRightDerivative d v y r₁ ≥ -C * (r₂ - r₁) := by
  obtain ⟨M, hM, hC⟩ := ballMaximum_radius_semiconvex d v hv y (A / 2) (B + 1)
    (by linarith) (by linarith)
  have hIn (r : ℝ) (hr : r ∈ Set.Icc A B) : r ∈ interior (Set.Icc (A / 2) (B + 1)) := by
    rw [interior_Icc]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  refine ⟨2 * M, by positivity, ?_, ?_⟩
  · intro r hr
    have h := (rightDeriv_eq_corrected_sub d v y M (A / 2) (B + 1) r hC (hIn r hr))
    rw [h.2]
    exact h.1
  · intro r₁ hr₁ r₂ hr₂ hrr
    convert! radiusRightDerivative_lower_increment d v y M (A / 2) (B + 1) hC r₁ r₂ (hIn r₁ hr₁) (hIn r₂ hr₂) hrr using 1 <;> ring

end HarmonicMeasure.Contact


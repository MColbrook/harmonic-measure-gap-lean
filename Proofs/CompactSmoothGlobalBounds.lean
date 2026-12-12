module

public import CompactC3Localization

@[expose] public section


/-! True global derivative bounds for one genuine smooth compact function.
Compact support of actual iterated derivatives handles points outside their
supports; no derivative bound is postulated. -/
noncomputable section
open Filter Set Function
open scoped ContDiff Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_smooth_global_C3_bound (f : E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hComp : HasCompactSupport f) :
    ∃ B : ℝ,0<B ∧ ∀ x,∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n f x‖≤B := by
  have hK (j : Fin 4) : ∃ K : ℝ,∀ x∈tsupport (iteratedFDeriv ℝ j.val f),
      ‖iteratedFDeriv ℝ j.val f x‖≤K :=
    (hComp.iteratedFDeriv j.val).isCompact.exists_bound_of_continuousOn
      (hf.iteratedFDeriv_right (m := ∞) (by simp)).continuous.continuousOn
  choose K hK using hK
  let B : ℝ := 1+∑ j : Fin 4,|K j|
  refine ⟨B,by dsimp only [B];positivity,?_⟩
  intro x n hn
  let j : Fin 4 := ⟨n,by omega⟩
  by_cases hx : x∈tsupport (iteratedFDeriv ℝ n f)
  · have hOne : |K j|≤∑ q : Fin 4,|K q| := Finset.single_le_sum
      (f := fun q : Fin 4 => |K q|) (fun q _ => abs_nonneg _) (Finset.mem_univ j)
    exact (hK j x hx).trans ((le_abs_self _).trans (by dsimp only [B];linarith))
  · have hz : iteratedFDeriv ℝ n f x=0 := by
      by_contra hn
      exact hx (subset_closure hn)
    rw [hz,norm_zero]
    dsimp only [B]
    positivity

end HarmonicMeasure.Annular

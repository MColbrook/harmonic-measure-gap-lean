module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

@[expose] public section


/-! A scale-uniform ratio passage. This helper preserves the order of the
positive denominator constant before the bandwidth and the final limit.
The eventual finite-budget premise is supplied by the actual finite witness
and entropy-rate theorems; it is not asserted here as an application result. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem eventual_ratio_lower_of_error_budget {α : Type*} (F : Filter α)
    (H Λ N err : α → ℝ) (s η c : ℝ) (hc : 0<c) (hη : 0≤η)
    (hN : ∀ᶠ n in F,0<N n) (hDen : ∀ᶠ n in F,c*N n≤Λ n)
    (hBudget : ∀ᶠ n in F,s*Λ n-(η*N n+err n)≤H n)
    (hErr : Tendsto (fun n => err n/N n) F (𝓝 0)) :
    ∀δ : ℝ,0<δ → ∀ᶠ n in F,s-η/c-δ≤H n/Λ n := by
  intro δ hδ
  have hRem := (tendsto_order.mp hErr).2 (c*δ) (mul_pos hc hδ)
  filter_upwards [hN,hDen,hBudget,hRem] with n hn hden hbudget hrem
  have hΛ : 0<Λ n := (mul_pos hc hn).trans_le hden
  have hE : err n≤(c*δ)*N n := (div_le_iff₀ hn).mp hrem.le
  have hCoeff : 0≤η/c+δ := by positivity
  have hS := mul_le_mul_of_nonneg_left hden hCoeff
  have hId : (η/c+δ)*(c*N n)=(η+c*δ)*N n := by field_simp [hc.ne'] <;> ring
  rw [hId] at hS
  apply (le_div_iff₀ hΛ).mpr
  nlinarith only [hbudget,hE,hS]

end HarmonicMeasure.WitnessEntropy

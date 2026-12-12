module

public import WitnessRatioLimit

@[expose] public section


/-! Section7's actual error terms: fine unmatched mass, coarse mesh scale,
slow enlargement and fixed entropy constants. No o(n) term is silently
removed. Uniform denominator and bandwidth constants are chosen before the
limit; the final ratio estimate follows from the separately proved budget. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem witness_error_div_tendsto_zero {α : Type*} (F : Filter α)
    (N bad coarse enlargement : α → ℝ) (s C0 b B A : ℝ)
    (hN : ∀ᶠ n in F,0< N n) (hNlim : Tendsto N F atTop)
    (hBad : Tendsto bad F (𝓝 0))
    (hCoarse : Tendsto (fun n => coarse n/N n) F (𝓝 0))
    (hEnlargement : Tendsto (fun n => enlargement n/N n) F (𝓝 0)) :
    Tendsto (fun n => (s*(coarse n+enlargement n)+s*C0*b*N n*bad n+s*B+A)/N n) F (𝓝 0) := by
  have hConst : Tendsto (fun n => (s*B+A)/N n) F (𝓝 0) := hNlim.const_div_atTop _
  have hSum := (((hCoarse.add hEnlargement).const_mul s).add (hBad.const_mul (s*C0*b))).add hConst
  have hLimit : Tendsto
      (fun n => s*(coarse n/N n+enlargement n/N n)+(s*C0*b)*bad n+(s*B+A)/N n) F (𝓝 0) := by
    simpa only [add_zero,mul_zero,zero_add] using hSum
  apply hLimit.congr'
  filter_upwards [hN] with n hn
  field_simp [hn.ne'] <;> ring

theorem eventual_ratio_lower_from_witness_budget {α : Type*} (F : Filter α)
    (H Λ N bad coarse enlargement : α → ℝ) (s η c C0 b B A : ℝ)
    (hs : 0≤ s) (hη : 0≤ η) (hc : 0< c)
    (hN : ∀ᶠ n in F,0< N n) (hNlim : Tendsto N F atTop)
    (hDen : ∀ᶠ n in F,c*N n≤ Λ n)
    (hBudget : ∀ᶠ n in F,s*Λ n-s*coarse n-s*enlargement n-s*C0*b*N n*bad n-
      s*(η*N n+B)-A≤ H n)
    (hBad : Tendsto bad F (𝓝 0))
    (hCoarse : Tendsto (fun n => coarse n/N n) F (𝓝 0))
    (hEnlargement : Tendsto (fun n => enlargement n/N n) F (𝓝 0)) :
    ∀δ : ℝ,0< δ → ∀ᶠ n in F,s-(s*η)/c-δ≤ H n/Λ n := by
  let err : α → ℝ := fun n => s*(coarse n+enlargement n)+s*C0*b*N n*bad n+s*B+A
  have hErr : Tendsto (fun n => err n/N n) F (𝓝 0) :=
    witness_error_div_tendsto_zero F N bad coarse enlargement s C0 b B A hN hNlim hBad hCoarse hEnlargement
  have hBudget' : ∀ᶠ n in F,s*Λ n-((s*η)*N n+err n)≤ H n := by
    filter_upwards [hBudget] with n hn
    dsimp only [err]
    nlinarith only [hn]
  exact eventual_ratio_lower_of_error_budget F H Λ N err s (s*η) c hc (mul_nonneg hs hη)
    hN hDen hBudget' hErr

end HarmonicMeasure.WitnessEntropy

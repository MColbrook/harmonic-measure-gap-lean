module

public import HarmonicMeasure.CompactSmoothIntegral
public import Mathlib.Order.Filter.Prod

@[expose] public section


/-! Passing a uniform zero limit over an actual full carrier through a finite
Bochner integral. No integral convergence is assumed as a premise. -/
noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace HarmonicMeasure.Heat

universe u v w
variable {X : Type u} {Y : Type v} {E : Type w}
  [MeasurableSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_integral_tendsto_zero_of_uniform_carrier
    (μ : Measure Y) [IsFiniteMeasure μ] (K : Set Y) (hμ : μ Kᶜ=0)
    (l : Filter X) (F : X → Y → E)
    (hlim : Tendsto (fun p : X × Y => ‖F p.1 p.2‖) (l ×ˢ 𝓟 K) (𝓝 0)) :
    Tendsto (fun x => ‖∫ y,F x y ∂μ‖) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := μ.real univ
  have hM : 0≤M := ENNReal.toReal_nonneg
  let δ := ε/(M+1)
  have hδ : 0<δ := div_pos hε (by linarith)
  have hsmall := Metric.tendsto_nhds.mp hlim δ hδ
  simp only [Real.dist_eq,sub_zero,abs_norm] at hsmall
  rw [eventually_prod_principal_iff] at hsmall
  filter_upwards [hsmall] with x hx
  have hb : ∀ᵐ y ∂μ,‖F x y‖≤δ := by
    filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
    exact (hx y hy).le
  have hi : ‖∫ y,F x y ∂μ‖≤δ*M := norm_integral_le_of_norm_le_const hb
  have hδM : δ*M<ε := by
    calc
      _ < δ*(M+1) := mul_lt_mul_of_pos_left (by linarith : M<M+1) hδ
      _ = ε := by dsimp [δ];field_simp
  simpa only [Real.dist_eq,sub_zero,abs_norm] using hi.trans_lt hδM

end HarmonicMeasure.Heat

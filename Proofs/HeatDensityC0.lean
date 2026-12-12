module

public import HeatTailC0
public import HeatSourceTime

@[expose] public section


/-! Literal finite-compact-source Gaussian densities vanish at infinity.
The common far-field Gaussian bound is proved from the actual source radius,
then integrated. This supplies a genuine C0 generator value for the actual
regularized source potential, including atomic sources. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ZeroAtInfty

namespace HarmonicMeasure.Heat

theorem density_le_gaussian_farField (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ M : ℝ} (hτ : 0 < τ) (hsource : ∀ᵐ y ∂μ, ‖y‖ ≤ M)
    {x : Ambient d} (hx : 2 * M ≤ ‖x‖) :
    density d μ τ x ≤ (μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (16 * τ)) := by
  have hpoint : ∀ᵐ y ∂μ, kernel d τ (x - y) ≤
      (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (16 * τ)) := by
    filter_upwards [hsource] with y hy
    have htriangle : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - y) y
    have hlow : ‖x‖ / 2 ≤ ‖x - y‖ := by linarith
    have hsq : (‖x‖ / 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hh := mul_nonneg (sub_nonneg.mpr hlow)
        (show 0 ≤ ‖x - y‖ + ‖x‖ / 2 by positivity)
      nlinarith
    have hexp : -‖x - y‖ ^ 2 / (4 * τ) ≤ -‖x‖ ^ 2 / (16 * τ) := by
      calc
        _ ≤ -(‖x‖ / 2) ^ 2 / (4 * τ) :=
          div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (Real.rpow_nonneg (by positivity) _)
  have hint := integral_mono_ae (density_integrand_integrable d μ K hK hμ τ x)
    (integrable_const ((4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
      Real.exp (-‖x‖ ^ 2 / (16 * τ)))) hpoint
  simpa only [density, integral_const, smul_eq_mul, mul_assoc, Measure.real_def] using hint

theorem density_tendsto_cocompact (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (density d μ τ) (cocompact (Ambient d)) (𝓝 0) := by
  obtain ⟨M, _hM, hsource⟩ := exists_ae_norm_bound_of_compact_source d μ K hK hμ
  have hn : Tendsto (fun x : Ambient d => ‖x‖) (cocompact (Ambient d)) atTop :=
    tendsto_norm_cocompact_atTop
  have hs : Tendsto (fun x : Ambient d => ‖x‖ ^ 2) (cocompact (Ambient d)) atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hn
  have he : Tendsto (fun x : Ambient d => -‖x‖ ^ 2 / (16 * τ))
      (cocompact (Ambient d)) atBot := by
    simpa only [neg_div, Function.comp_def] using
      tendsto_neg_atTop_atBot.comp (hs.atTop_div_const (by positivity : 0 < 16 * τ))
  have hlim := (Real.tendsto_exp_atBot.comp he).const_mul
    ((μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2))
  have hdecay : Tendsto (fun x : Ambient d =>
      (μ univ).toReal * (4 * Real.pi * τ) ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (16 * τ))) (cocompact (Ambient d)) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using hlim
  apply squeeze_zero' (Eventually.of_forall fun x =>
    integral_nonneg (fun y => (kernel_pos d hτ (x - y)).le)) _ hdecay
  filter_upwards [hn.eventually (eventually_ge_atTop (2 * M))] with x hx
  exact density_le_gaussian_farField d μ K hK hμ hτ hsource hx

def densityC0 (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (τ : ℝ) (hτ : 0 < τ) : C₀(Ambient d, ℝ) :=
  ⟨⟨density d μ τ, (density_contDiff d μ K hK hμ τ).continuous⟩,
    density_tendsto_cocompact d μ K hK hμ hτ⟩


end HarmonicMeasure.Heat

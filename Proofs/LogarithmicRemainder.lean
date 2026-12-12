module

public import LogarithmicRates

@[expose] public section


/-! Explicit bounded remainders vanish after division by the manuscript's
positive logarithmic scale. Conclusions use eventual inequalities. -/
noncomputable section
open Filter
open scoped Topology
namespace HarmonicMeasure.Heat

theorem transfer_logScale_lower_of_bounded_error (A B : ℝ → ℝ) (c C : ℝ)
    (herror : ∀ ρ : ℝ,0<ρ → |A ρ-B ρ|≤C)
    (hB : ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),c-ε≤B ρ/logScale ρ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),c-ε≤A ρ/logScale ρ := by
  intro ε hε
  have hC : Tendsto (fun ρ : ℝ => C/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    logScale_tendsto.const_div_atTop C
  have he := hC.eventually (gt_mem_nhds (show (0 : ℝ)<ε/2 by linarith))
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ ∧ ρ<1 :=
    (show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ from self_mem_nhdsWithin).and ((eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hsmall,he,hB (ε/2) (by linarith)] with ρ hρ heρ hbρ
  have herr := (abs_le.mp (herror ρ hρ.1)).1
  have hdiv := div_le_div_of_nonneg_right herr (logScale_pos hρ.1 hρ.2).le
  rw [sub_div,neg_div] at hdiv
  linarith

theorem transfer_logScale_upper_of_bounded_error (A B : ℝ → ℝ) (c C : ℝ)
    (herror : ∀ ρ : ℝ,0<ρ → |A ρ-B ρ|≤C)
    (hB : ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),B ρ/logScale ρ≤c+ε) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),A ρ/logScale ρ≤c+ε := by
  have herr : ∀ ρ : ℝ,0<ρ → |(-A ρ)-(-B ρ)|≤C := by
    intro ρ hρ
    simpa only [neg_sub_neg,abs_sub_comm] using herror ρ hρ
  have hb : ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),-c-ε≤(-B ρ)/logScale ρ := by
    intro ε hε
    exact (hB ε hε).mono fun ρ h => by rw [neg_div];linarith
  have h := transfer_logScale_lower_of_bounded_error (fun ρ => -A ρ) (fun ρ => -B ρ) (-c) C herr hb
  intro ε hε
  exact (h ε hε).mono fun ρ h => by rw [neg_div] at h;linarith

end HarmonicMeasure.Heat

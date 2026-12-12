module

public import HeatMarkRates
public import LogarithmicProfiles

@[expose] public section


/-! Actual logarithmic consequences of the manuscript's source growth assumption.
One constant is selected before all positive length scales. The gradient
profile has value infinity at critical points for the moving-point Fatou step. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal InnerProductSpace
namespace HarmonicMeasure.Heat

theorem actual_mark_logarithms (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1) (y z : Ambient d)
    {s C r₀ : ℝ} (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ)) (hC : 0≤C) (hr₀ : 0<r₀)
    (hcontact : newtonianPotential d μ y=1)
    (hball : ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      s-(d : ℝ)+2-ε≤(-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ ∧
      Real.log (density d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z))/logScale ρ≤(d : ℝ)-s+ε ∧
      ENNReal.ofReal (s-(d : ℝ)+2-ε)≤
        shiftedLogProfile (logScale ρ) (Real.log ((2*(2 : ℝ)^((d : ℝ)/2))/ρ))
          ‖gradient (vacancy d μ (ρ^2)) (y+(Real.sqrt 2*ρ) • z)‖ := by
  obtain ⟨M,hM,hb⟩ := actual_mark_rates d hd μ hU y z hs hsd hC hr₀ hcontact hball
  have hv := eventually_negativeLog_lower_of_power_bound
    (fun ρ => vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)) hM
    (fun ρ hρ => ⟨(vacancy_pos_le_one d hd μ K hK hμ hmass hU (sq_pos_of_pos hρ) _).1,(hb ρ hρ).2.1⟩)
  have hf := eventually_uniform_log_upper_of_power_bound
    (fun ρ (_ : Unit) => density d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)) hM
    (fun ρ hρ _ => ⟨density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ) _,(hb ρ hρ).1⟩)
  have hg := eventually_shiftedLogProfile_lower_of_power_bound
    (fun ρ => ‖gradient (vacancy d μ (ρ^2)) (y+(Real.sqrt 2*ρ) • z)‖)
    (fun ρ => Real.log ((2*(2 : ℝ)^((d : ℝ)/2))/ρ)) hM
    (fun ρ hρ => ⟨norm_nonneg _,(hb ρ hρ).2.2⟩)
    (log_div_scale_tendsto_one (by positivity : 0<2*(2 : ℝ)^((d : ℝ)/2)))
  intro ε hε
  filter_upwards [hv ε hε,hf ε hε,hg ε hε] with ρ hV hF hG
  refine ⟨hV,?_,?_⟩
  · have hh := hF ()
    linarith
  · convert hG using 1 <;> congr 1 <;> ring

theorem density_le_global_scale (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) :
    ∃ M : ℝ,0<M ∧ ∀ ρ : ℝ,0<ρ → ∀ x,density d μ (ρ^2) x≤M*ρ^(-(d : ℝ)) := by
  let C : ℝ := (μ univ).toReal*(4*Real.pi)^(-(d : ℝ)/2)
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨1+C,by linarith,?_⟩
  intro ρ hρ x
  have hb := density_le_mass_prefactor d μ K hK hμ (sq_pos_of_pos hρ) x
  have heq : (μ univ).toReal*(4*Real.pi*(ρ^2))^(-(d : ℝ)/2)=C*ρ^(-(d : ℝ)) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ)≤4*Real.pi) (sq_nonneg ρ)]
    rw [←Real.rpow_natCast_mul hρ.le 2 (-(d : ℝ)/2)]
    have hE : (2 : ℝ)*(-(d : ℝ)/2)=-(d : ℝ) := by ring
    norm_num only [Nat.cast_ofNat]
    rw [hE]
    dsimp [C]
    ring
  rw [heq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ.le _))

theorem eventually_global_density_log_upper (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) (hmass : 0<μ univ) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x,Real.log (density d μ (ρ^2) x)/logScale ρ≤(d : ℝ)+ε := by
  obtain ⟨M,hM,hb⟩ := density_le_global_scale d μ K hK hμ
  have h := eventually_uniform_log_upper_of_power_bound (fun ρ x => density d μ (ρ^2) x) hM
    (fun ρ hρ x => ⟨density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ) x,hb ρ hρ x⟩)
  simpa only [neg_neg] using h

end HarmonicMeasure.Heat

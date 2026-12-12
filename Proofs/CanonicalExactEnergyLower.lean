module

public import ActualAEEnergyLower
public import LocalDimensionGrowth
public import NewtonianCanonical

@[expose] public section


/-! The lower half of manuscript heatdim for the literal canonical charge.
Exact dimensionality gives every strictly smaller local growth exponent;
almost-everywhere contact and the actual source equation are proved properties
of the canonical charge. We then let the strict exponent approach s. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem canonical_exact_energy_lower (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K≠0)
    {s : ℝ≥0} (hs : (d : ℝ)-1<(s : ℝ)) (hsd : (s : ℝ)<(d : ℝ))
    (hExact : IsExactDimensional (canonicalCapacitaryMeasure d hd K hK) s)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈K,∀ᶠ x in 𝓝 y,ψ x=1) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (((s : ℝ)-(d : ℝ)+2)*(μ univ).toReal-ε≤
        (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ) ∧
      (((s : ℝ)-(d : ℝ)+1)*(μ univ).toReal-ε≤
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/logScale ρ) := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,hU,
    _hEnergy,hContact,_hpolar,_hIfinite,_hUlp,hg,_hgi,_hloc,hw,hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  have hmass : 0<μ univ := by rw [hmassCap];exact pos_iff_ne_zero.mpr hcap
  let M : ℝ := (μ univ).toReal
  have hM : 0<M := ENNReal.toReal_pos hmass.ne' (measure_ne_top μ univ)
  have hψAE : ∀ᵐ y ∂μ,∀ᶠ x in 𝓝 y,ψ x=1 :=
    (show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hcarrier).mono fun y hy => hψone y hy
  intro ε hε
  have hFrac : 0<ε/(2*M) := div_pos hε (mul_pos (by norm_num) hM)
  obtain ⟨t,htLow,hts⟩ := exists_between
    (show max ((d : ℝ)-1) ((s : ℝ)-ε/(2*M))<(s : ℝ) from max_lt hs (by linarith))
  have htd : (d : ℝ)-1<t := (le_max_left _ _).trans_lt htLow
  have htsd : t<(d : ℝ) := hts.trans hsd
  have hGrowth := ae_small_ball_growth_of_ae_localLogRatio_tendsto μ hts hExact.2
  have hGood : ∀ᵐ y ∂μ,newtonianPotential d μ y=1 ∧ (∀ᶠ x in 𝓝 y,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^t) := by
    filter_upwards [hContact,hψAE,hGrowth] with y hy hψy hGy
    exact ⟨hy,hψy,hGy⟩
  have hW := actual_W_lower_ae d hd μ K hK hcarrier hmass hU hg hw hsource htd htsd ψ hψ hcψ hψn hGood
  have hH := actual_Hnn_lower_ae d hd μ K hK hcarrier hmass hU hg hw hsource htd htsd ψ hψ hcψ hψn hψle hGood
  have hNear : (s : ℝ)-ε/(2*M)<t := (le_max_right _ _).trans_lt htLow
  have hNearM := mul_lt_mul_of_pos_right hNear hM
  have hCancel : ε/(2*M)*M=ε/2 := by field_simp [hM.ne'] <;> ring
  filter_upwards [hW (ε/2) (by linarith),hH (ε/2) (by linarith)] with ρ hWρ hHρ
  constructor
  · apply le_trans ?_ hWρ
    change ((s : ℝ)-(d : ℝ)+2)*M-ε≤(t-(d : ℝ)+2)*M-ε/2
    nlinarith only [hNearM,hCancel]
  · apply le_trans ?_ hHρ
    change ((s : ℝ)-(d : ℝ)+1)*M-ε≤(t-(d : ℝ)+1)*M-ε/2
    nlinarith only [hNearM,hCancel]

end HarmonicMeasure.Heat

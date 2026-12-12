module

public import CapacitaryEntropyJensen
public import CapacitaryEntropyGrowth
public import LogarithmicOpeningRate

@[expose] public section


/-! Manuscript Lemma3.2, for the literal canonical capacitary charge and
its actual heat regularization. The nonnegative error function is explicit
and its quotient by log(1/rho) tends to zero. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_paraboloid_entropy_eventually (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∀ η : ℝ,0<η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      ((1/2 : ℝ)*(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)-
        (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x)))/logScale ρ≤η := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  let Y := fun ρ : ℝ => ∫ x,ψ x*paraboloidOpening d (vacancy d μ (ρ^2)) x
  let H := fun ρ : ℝ => ∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x)
  let Z := fun ρ : ℝ => (1/2 : ℝ)*(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)
  obtain ⟨D,c,hD,hc,hCorrection⟩ := canonical_capacitary_entropy_correction d hd K hK hcap ψ hψ hcψ hψn
  obtain ⟨B,hB,hGrowth⟩ := canonical_capacitary_density_entropy_growth d hd K hK hcap ψ hψ hcψ hψn
  have hData : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),H ρ≤B*logScale ρ ∧
      Y ρ≤H ρ+D+c*Real.log (max 1 (Y ρ)) ∧ Z ρ≤H ρ+D+c*Real.log (max 1 (Y ρ)) := by
    filter_upwards [hGrowth,self_mem_nhdsWithin] with ρ hG hρ
    exact ⟨hG,hCorrection (ρ^2) (sq_pos_of_pos hρ)⟩
  exact entropy_gap_eventually_of_opening Y H Z hD hc hB hData

theorem canonical_capacitary_paraboloid_entropy (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ R : ℝ → ℝ,Tendsto (fun ρ => R ρ/logScale ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      ∀ ρ : ℝ,0<ρ → 0≤R ρ ∧
        (1/2 : ℝ)*(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)≤
          (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))+R ρ := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  let gap := fun ρ : ℝ => (1/2 : ℝ)*(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)-
    (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))
  let R := fun ρ : ℝ => max 0 (gap ρ)
  have hGap := canonical_capacitary_paraboloid_entropy_eventually d hd K hK hcap ψ hψ hcψ hψn
  have hL : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<logScale ρ :=
    logScale_tendsto.eventually (eventually_gt_atTop 0)
  refine ⟨R,?_,?_⟩
  · apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards [hL] with ρ hLρ
      exact ha.trans_le (div_nonneg (le_max_left _ _) hLρ.le)
    · intro b hb
      filter_upwards [hL,hGap (b/2) (by linarith)] with ρ hLρ hGapρ
      have hg : gap ρ≤(b/2)*logScale ρ := (div_le_iff₀ hLρ).mp hGapρ
      have hR : R ρ≤(b/2)*logScale ρ := max_le (by positivity) hg
      exact ((div_le_iff₀ hLρ).mpr hR).trans_lt (by linarith)
  · intro ρ _hρ
    refine ⟨le_max_left _ _,?_⟩
    have hh : gap ρ≤R ρ := le_max_right _ _
    dsimp only [gap] at hh
    linarith only [hh]

end HarmonicMeasure.Heat

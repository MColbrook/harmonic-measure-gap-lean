module

public import ActualLocalMarks
public import NewtonianCanonical

@[expose] public section


/-! Paper-domain specialization of the localized marks lemma. The measure
is the literal canonical capacitary charge, proved equal to capacity times
every actual minimizing probability. Its L2 gradient and source equation
are obtained from the proved source-data theorem, rather than required as
extra hypotheses. The paper fixes this measure in TeX174. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_localized_marks (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∀ (F : Set (Ambient d)) (hF : IsCompact F) (hFK : F⊆K) (hmassF : 0<μ F) {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (hcontact : ∀ y∈F,newtonianPotential d μ y=1)
    (hball : ∀ y∈F,∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1)
    (U : Set (Ambient d)) (hψU : tsupport ψ⊆U)
      (εmass : ℝ) (hMassError : (μ (closure U \ F)).toReal≤εmass),
    let δ : ℝ := (d : ℝ)-s
    ∀ η : ℝ,0<η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (2-δ)*(μ F).toReal-η≤(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ ∧
      (1-δ)*(μ F).toReal-εmass-η≤
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/logScale ρ ∧
      (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ≤
        δ*(μ F).toReal+(d : ℝ)*εmass+η := by
  dsimp only
  intro F hF hFK hmassF s hs hsd hcontact hball ψ hψ hcψ hψn hψle hψone U hψU εmass hMassError
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,hg,_hgi,_hloc,hw,hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  let μ := canonicalCapacitaryMeasure d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  have hmass : 0<μ univ := by rw [hmassCap];exact hcap
  exact actual_localized_marks d hd μ K hK hcarrier hmass hU hg hw hsource F hF hs hsd
    hcontact hball ψ hψ hcψ hψn hψle hψone U hψU εmass hMassError

end HarmonicMeasure.Heat

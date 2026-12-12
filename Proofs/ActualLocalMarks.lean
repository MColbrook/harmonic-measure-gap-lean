module

public import ActualLocalizedWLower
public import ActualLocalizedHnnLower
public import ActualDensityEntropyUpper

@[expose] public section


/-! Full three-estimate localized marks lemma (Lemma3.1 of the manuscript).
The conclusions are eventual inequalities, equivalent to the intended
extended lower/upper limits even if a normalized integral is unbounded.
Every heat object is the literal convolution/tail vacancy of the source. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_localized_marks (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {g₀ : Ambient d → Ambient d} (hg₀ : MemLp g₀ 2 volume)
    (hw : BMCompactPDE.HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g₀)
    (hsource : ∀ φ : Ambient d → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x,φ x ∂μ)=∫ x,inner ℝ (g₀ x) (gradient φ x))
    (F : Set (Ambient d)) (hF : IsCompact F) {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (hcontact : ∀ y∈F,newtonianPotential d μ y=1)
    (hball : ∀ y∈F,∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1)
    (U : Set (Ambient d)) (hψU : tsupport ψ⊆U)
    (εmass : ℝ) (hMassError : (μ (closure U \ F)).toReal≤εmass) :
    let δ : ℝ := (d : ℝ)-s
    ∀ η : ℝ,0<η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (2-δ)*(μ F).toReal-η≤(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ ∧
      (1-δ)*(μ F).toReal-εmass-η≤
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/logScale ρ ∧
      (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ≤
        δ*(μ F).toReal+(d : ℝ)*εmass+η := by
  dsimp only
  have hW := actual_localized_W_lower d hd μ K hK hμ hmass hU hg₀ hw hsource F hF hs hsd
    hcontact hball ψ hψ hcψ hψn hψone
  have hH := actual_localized_Hnn_lower d hd μ K hK hμ hmass hU hg₀ hw hsource F hF hs hsd
    hcontact hball ψ hψ hcψ hψn hψle hψone U hψU
  have hf := actual_localized_density_entropy_upper d hd μ K hK hμ hmass hU F hF hs hsd
    hcontact hball ψ hψ hcψ hψn hψle U hψU
  have hdError := mul_le_mul_of_nonneg_left hMassError (Nat.cast_nonneg d : (0 : ℝ)≤d)
  intro η hη
  filter_upwards [hW η hη,hH η hη,hf η hη] with ρ hWρ hHρ hfρ
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · linarith

end HarmonicMeasure.Heat

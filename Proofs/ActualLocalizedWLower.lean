module

public import ActualVacancyFatou
public import EntropyEnergyIdentity
public import LogarithmicRemainder

@[expose] public section


/-! The first localized estimate of Lemma3.1 for the actual heat source.
The PDE and bounded entropy remainder are proved from the genuine weak
source equation; no heat-entropy or desired lower-bound premise is used. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_localized_W_lower (d : ℕ) (hd : 3≤d)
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
    (hψn : ∀ x,0≤ψ x) (hψone : ∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s-(d : ℝ)+2)*(μ F).toReal-ε≤
        (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ := by
  have hfatou := actual_vacancy_log_fatou d hd μ K hK hμ hmass hU F hF hs hsd
    hcontact hball ψ hψ hcψ hψn hψone
  apply transfer_logScale_lower_of_bounded_error
    (fun ρ => ∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)
    (fun ρ => ∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))
    ((s-(d : ℝ)+2)*(μ F).toReal) (∫ x,|hessianTrace ψ x|) ?_ hfatou
  intro ρ hρ
  have hv := vacancy_contDiff d hd μ K hK hμ (sq_pos_of_pos hρ)
  have hvbounds := fun x => vacancy_pos_le_one d hd μ K hK hμ hmass hU (sq_pos_of_pos hρ) x
  have hR := entropy_energy_uniform_remainder d (vacancy d μ (ρ^2)) ψ hv
    (fun x => (hvbounds x).1) (fun x => (hvbounds x).2) hψ hcψ
  have htrace : hessianTrace (vacancy d μ (ρ^2))=density d μ (ρ^2) :=
    funext (hessianTrace_vacancy_eq_density d hd μ K hK hμ hU hg₀ hw hsource (sq_pos_of_pos hρ))
  rw [htrace] at hR
  have hneg : (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))=
      -(∫ x,ψ x*(density d μ (ρ^2) x*Real.log (vacancy d μ (ρ^2) x))) := by
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  rw [hneg,sub_neg_eq_add]
  exact hR

end HarmonicMeasure.Heat

module
public import PalomarAnalyticStatementBridges
public import CapacitaryLocalMarks

/-! Literal localized marks for the fixed canonical capacitary charge.
Only fixed-definition equalities and positive-time heat representation are
used to transport the three previously checked source estimates. -/
@[expose] public section

set_option backward.proofsInPublic true

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace
namespace PalomarHarmonic.Proofs

 theorem lemma_2_2 (d : ℕ) (hd : 3≤d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K≠0) :
  let μ := charge d hd K hK hcap
  ∀ (F : Set (E d)), IsCompact F → F⊆K → 0<μ F → ∀ s : ℝ,(d : ℝ)-1<s → s<(d : ℝ) →
  (∀ y∈F,potential d μ y=1) →
  (∀ y∈F,∃ C r : ℝ,0≤C ∧ 0<r ∧ ∀ a : ℝ,0<a → a<r → μ (ball y a)≤ENNReal.ofReal (C*a^s)) →
  ∀ ψ : E d→ℝ, Test ψ → (∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1) →
  ∀ (U : Set (E d)) (ε : ℝ), tsupport ψ⊆U → (μ (closure U\F)).toReal≤ε →
  ∀ η : ℝ,0<η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
    (s-(d : ℝ)+2)*(μ F).toReal-η≤(∫ x,ψ x*W (vacancy d μ (ρ^2)) x)/ell ρ ∧
    (s-(d : ℝ)+1)*(μ F).toReal-ε-η≤(∫ x,ψ x*Hnn (vacancy d μ (ρ^2)) x)/ell ρ ∧
    (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/ell ρ≤
      ((d : ℝ)-s)*(μ F).toReal+(d : ℝ)*ε+η := by
  dsimp only
  rw [charge_eq_canonical]
  intro F hF hFK hmass s hs hsd hcontact hball ψ hψ hψone U ε hψU hMass η hη
  have hcapN : HarmonicMeasure.Potential.newtonianCapacityOn d K≠0 := by
    simpa only [capacity_eq_native] using hcap
  have hc : ∀ y∈F,HarmonicMeasure.Potential.newtonianPotential d
      (HarmonicMeasure.Potential.canonicalCapacitaryMeasure d hd K hK) y=1 := by
    simpa only [potential_eq_native] using hcontact
  have ht := HarmonicMeasure.Heat.canonical_capacitary_localized_marks d hd K hK
    (pos_iff_ne_zero.mpr hcapN) F hF hFK hmass hs hsd hc hball
    ψ hψ.1 hψ.2.1 (fun x => (hψ.2.2 x).1) (fun x => (hψ.2.2 x).2)
    hψone U hψU ε hMass η hη
  filter_upwards [ht,self_mem_nhdsWithin] with ρ hρ hpos
  change 0<ρ at hpos
  have hv := vacancy_charge_eq_native d hd K hK hcap (sq_pos_of_pos hpos)
  rw [charge_eq_canonical] at hv
  simp only [hv,W_eq_native,Hnn_eq_native,density_eq_native,ell,
    HarmonicMeasure.Heat.logScale]
  simpa only [HarmonicMeasure.Heat.logScale,show (2 : ℝ)-((d : ℝ)-s)=s-(d : ℝ)+2 by ring,
    show (1 : ℝ)-((d : ℝ)-s)=s-(d : ℝ)+1 by ring] using hρ

end PalomarHarmonic.Proofs

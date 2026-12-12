module

public import CompactMeasureCutoff
public import CapacitaryLocalMarks
public import CapacitaryParaboloidEntropy

@[expose] public section


/-! The genuine localized contradiction in Theorem1.1. A compact positive
contact/growth set cannot have exponent above d-2/3. The smooth tests and
arbitrarily small measure collars are constructed, rather than assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_growth_exponent_le (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∀ (F : Set (Ambient d)) (hF : IsCompact F) (hFK : F⊆K) (hmassF : 0<μ F) {s : ℝ}
      (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
      (hcontact : ∀ y∈F,newtonianPotential d μ y=1)
      (hball : ∀ y∈F,∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
        ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)),
      s≤(d : ℝ)-2/3 := by
  dsimp only
  intro F hF hFK hmassF s hs hsd hcontact hball
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,_hmassCap,_hmassVar,_hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,_hg,_hgi,_hloc,_hw,_hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  by_contra hnot
  have hsBad : (d : ℝ)-2/3<s := lt_of_not_ge hnot
  let m := (μ F).toReal
  have hm : 0<m := ENNReal.toReal_pos hmassF.ne' (measure_ne_top μ F)
  let A := (3*s-3*(d : ℝ)+2)*m
  have hA : 0<A := mul_pos (by linarith) hm
  let ε := A/(10*(d : ℝ))
  let η := A/10
  have hdR : (0 : ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hε : 0<ε := div_pos hA (by positivity)
  have hη : 0<η := div_pos hA (by norm_num)
  obtain ⟨U,ψ,_hUopen,hψ,hcψ,hψn,hψle,hψone,hψU,hMass⟩ :=
    exists_smooth_cutoff_small_mass_collar d μ F hF hε
  have hMarks := canonical_capacitary_localized_marks d hd K hK hcap F hF hFK hmassF hs hsd
    hcontact hball ψ hψ hcψ hψn hψle hψone U hψU ε hMass η hη
  have hEntropy := canonical_capacitary_paraboloid_entropy_eventually d hd K hK hcap ψ hψ hcψ hψn η hη
  obtain ⟨ρ,hMarkρ,hEntropyρ⟩ := (hMarks.and hEntropy).exists
  have hW := hMarkρ.1
  have hH := hMarkρ.2.2
  change (2-((d : ℝ)-s))*m-η≤(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ at hW
  change (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ≤
    ((d : ℝ)-s)*m+(d : ℝ)*ε+η at hH
  change ((1/2 : ℝ)*(∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)-
    (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x)))/logScale ρ≤η at hEntropyρ
  simp only [sub_div,mul_div_assoc] at hEntropyρ
  have hScale : (d : ℝ)*ε=A/10 := by dsimp only [ε];field_simp <;> ring
  have hEta : 10*η=A := by dsimp only [η];ring
  have hIdentity : A=(s-(d : ℝ)+2)*m-2*(((d : ℝ)-s)*m) := by dsimp only [A];ring
  nlinarith only [hW,hH,hEntropyρ,hScale,hEta,hIdentity,hA]

end HarmonicMeasure.Heat

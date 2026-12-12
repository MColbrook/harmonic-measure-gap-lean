module

public import ActualVacancyReverseFatou
public import ExactDimensionScaling
public import EntropyEnergyIdentity
public import LogarithmicRemainder
public import HeatVacancyPDE

@[expose] public section


/-! The upper energy estimate of manuscript Lemma4.1 (heatdim), for the
actual canonical capacitary heat vacancy. The literal coded equilibrium
probability's exact dimension and the genuine adjacent cylinder-mass lower
bound supply the pointwise limit and integrable Gaussian dominator. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem canonical_coded_W_upper {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (hHalf : S.attractor⊆Metric.closedBall (0 : Ambient d) (1/2))
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/logScale ρ≤
        ((s : ℝ)-(d : ℝ)+2)*(μ univ).toReal+ε := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,hg,_hgi,_hloc,hw,hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hmass : 0<μ univ := by rw [hmassCap];exact pos_iff_ne_zero.mpr hcap
  have hExactCanon := canonical_coded_isExactDimensional d S hd ν hcap hE hExact
  obtain ⟨C,hC,hDom⟩ := canonical_coded_negativeLog_gaussian_dominator d S hd ν hcap hE hHalf p hp hp1 hLower
  have hUpper := actual_vacancy_log_reverse_fatou d hd μ S.attractor S.attractor_compact hcarrier hmass hU
    hExactCanon.2 C hC hDom ψ hψ hcψ hψn hψle hψone
  apply transfer_logScale_upper_of_bounded_error
    (fun ρ => ∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)
    (fun ρ => ∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))
    (((s : ℝ)-(d : ℝ)+2)*(μ univ).toReal) (∫ x,|hessianTrace ψ x|) ?_ hUpper
  intro ρ hρ
  have hv := vacancy_contDiff d hd μ S.attractor S.attractor_compact hcarrier (sq_pos_of_pos hρ)
  have hvbounds := fun x => vacancy_pos_le_one d hd μ S.attractor S.attractor_compact hcarrier hmass hU (sq_pos_of_pos hρ) x
  have hR := entropy_energy_uniform_remainder d (vacancy d μ (ρ^2)) ψ hv
    (fun x => (hvbounds x).1) (fun x => (hvbounds x).2) hψ hcψ
  have hTrace : hessianTrace (vacancy d μ (ρ^2))=density d μ (ρ^2) :=
    funext (hessianTrace_vacancy_eq_density d hd μ S.attractor S.attractor_compact hcarrier hU hg hw hsource (sq_pos_of_pos hρ))
  rw [hTrace] at hR
  have hNeg : (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))=
      -(∫ x,ψ x*(density d μ (ρ^2) x*Real.log (vacancy d μ (ρ^2) x))) := by
    rw [←integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by ring
  rw [hNeg,sub_neg_eq_add]
  exact hR

theorem canonical_coded_normalized_W_upper {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (hHalf : S.attractor⊆Metric.closedBall (0 : Ambient d) (1/2))
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/((μ univ).toReal*logScale ρ)≤
        (s : ℝ)-(d : ℝ)+2+ε := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,hmassCap,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hM : 0<(μ univ).toReal := ENNReal.toReal_pos (by rw [hmassCap];exact hcap) (measure_ne_top μ univ)
  have hUpper := canonical_coded_W_upper d S hd ν hcap hE hHalf p hp hp1 hLower hExact ψ hψ hcψ hψn hψle hψone
  intro ε hε
  have hLp : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<logScale ρ := logScale_tendsto.eventually (eventually_gt_atTop 0)
  filter_upwards [hUpper (ε*(μ univ).toReal) (mul_pos hε hM),hLp] with ρ hUp hL
  have hDiv := div_le_div_of_nonneg_right hUp hM.le
  dsimp only [μ] at hM hDiv ⊢
  convert! hDiv using 1 <;> field_simp [hM.ne',hL.ne'] <;> ring

end HarmonicMeasure.Heat

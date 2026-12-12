module

public import GaussianMovingTest
public import MarkLogarithms
public import FilterFatouBounds
public import HeatVacancyPDE

@[expose] public section


/-! The first moving-point Fatou bound in Lemma3.1, for the literal heat
vacancy and literal heat density of a finite compact source. Source-ball
growth and potential contact are the only pointwise rate assumptions. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_vacancy_log_fatou (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    (F : Set (Ambient d)) (hF : IsCompact F) {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (hcontact : ∀ y∈F,newtonianPotential d μ y=1)
    (hball : ∀ y∈F,∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψone : ∀ y∈F,∀ᶠ x in 𝓝 y,ψ x=1) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s-(d : ℝ)+2)*(μ F).toReal-ε≤
        (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))/logScale ρ := by
  let ν := μ.prod (standardGaussian d)
  let Φ : ℝ → Ambient d → ℝ := fun ρ x => ψ x*((-Real.log (vacancy d μ (ρ^2) x))/logScale ρ)
  let A : ℝ → Ambient d × Ambient d → ℝ := fun ρ p => Φ ρ (movingPoint d ρ p)
  let S : Set (Ambient d × Ambient d) := F ×ˢ univ
  let B : Ambient d × Ambient d → ℝ := S.indicator (fun _ => s-(d : ℝ)+2)
  have hspos : 0≤s-(d : ℝ)+2 := by
    have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hS : MeasurableSet S := hF.measurableSet.prod MeasurableSet.univ
  have hB : Integrable B ν := (integrable_const _).indicator hS
  have hBn : ∀ᵐ p ∂ν,0≤B p := ae_of_all _ fun p =>
    Set.indicator_nonneg (fun _ _ => hspos) p
  have hBint : (∫ p,B p ∂ν)=(s-(d : ℝ)+2)*(μ F).toReal := by
    have hmassS : ν S=μ F := by
      dsimp [ν,S]
      rw [Measure.prod_prod]
      simp only [measure_univ,mul_one]
    change (∫ p,S.indicator (fun _ => s-(d : ℝ)+2) p ∂ν)=_
    rw [integral_indicator_const _ hS]
    change (ν S).toReal*(s-(d : ℝ)+2)=_
    rw [hmassS]
    ring
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ ∧ ρ<1 := by
    exact (show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds)
  have hPhi (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) :
      Continuous (Φ ρ) ∧ (∀ x,0≤Φ ρ x) ∧ HasCompactSupport (Φ ρ) := by
    have hv := vacancy_contDiff d hd μ K hK hμ (sq_pos_of_pos hρ)
    have hpos := fun x => vacancy_pos_le_one d hd μ K hK hμ hmass hU (sq_pos_of_pos hρ) x
    have hlog : Continuous (fun x => Real.log (vacancy d μ (ρ^2) x)) :=
      hv.continuous.log (fun x => (hpos x).1.ne')
    refine ⟨hψ.continuous.mul (hlog.neg.div_const _),?_,hcψ.mul_right⟩
    intro x
    exact mul_nonneg (hψn x) (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hpos x).1.le (hpos x).2))
      (logScale_pos hρ hρ1).le)
  have hRep (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) :
      Integrable (A ρ) ν ∧
        (∫ p,A ρ p ∂ν)=
          (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))/logScale ρ := by
    have hP := hPhi ρ hρ hρ1
    have hdensity : Continuous (density d μ (ρ^2)) := (density_contDiff d μ K hK hμ _).continuous
    have hi : Integrable (fun x => Φ ρ x*density d μ (ρ^2) x) :=
      (hP.1.mul hdensity).integrable_of_hasCompactSupport hP.2.2.mul_right
    have hr := integral_density_moving_product_nonneg d μ hρ hP.1.measurable hP.2.1 hi
    refine ⟨hr.1,?_⟩
    change (∫ p,Φ ρ (movingPoint d ρ p) ∂ν)=_
    rw [←hr.2,←integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [Φ];ring
  have hAi : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Integrable (A ρ) ν :=
    hsmall.mono fun ρ hρ => (hRep ρ hρ.1 hρ.2).1
  have hAn : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀ᵐ p ∂ν,0≤A ρ p :=
    hsmall.mono fun ρ hρ => ae_of_all _ fun p => (hPhi ρ hρ.1 hρ.2).2.1 _
  have hpoint : ∀ᵐ p ∂ν,∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),B p-ε≤A ρ p := by
    apply ae_of_all
    rintro ⟨y,z⟩ ε hε
    by_cases hy : y∈F
    · obtain ⟨C,r₀,hC,hr₀,hgrowth⟩ := hball y hy
      have hm := actual_mark_logarithms d hd μ K hK hμ hmass hU y z hs hsd hC hr₀
        (hcontact y hy) hgrowth ε hε
      have hcut := moving_cutoff_eventually_one d ψ y z (hψone y hy)
      filter_upwards [hm,hcut] with ρ hmark hcutρ
      have hBval : B (y,z)=s-(d : ℝ)+2 :=
        Set.indicator_of_mem (show (y,z)∈S from ⟨hy,mem_univ _⟩) _
      rw [hBval]
      change s-(d : ℝ)+2-ε≤ψ (movingPoint d ρ (y,z))*
        ((-Real.log (vacancy d μ (ρ^2) (movingPoint d ρ (y,z))))/logScale ρ)
      rw [hcutρ,one_mul]
      exact hmark.1
    · filter_upwards [hsmall] with ρ hρ
      have h0 := (hPhi ρ hρ.1 hρ.2).2.1 (movingPoint d ρ (y,z))
      have hn : (y,z)∉S := fun h => hy h.1
      simp only [B,Set.indicator_of_notMem hn,zero_sub]
      exact (by linarith : -ε≤0).trans h0
  have hbound := fatou_eventually_integral_of_pointwise_lower hAi hAn hB hBn hpoint
  intro ε hε
  filter_upwards [hsmall,hbound ε hε] with ρ hρ hb
  rwa [hBint,(hRep ρ hρ.1 hρ.2).2] at hb

end HarmonicMeasure.Heat

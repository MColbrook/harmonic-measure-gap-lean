module

public import ActualVacancyFatou
public import ExtendedLogProfile

@[expose] public section


/-! The second moving-point Fatou argument in Lemma3.1. The positive
extended logarithmic profile retains infinity at zero gradient, including
at moving critical points. Its fixed-time integral is identified only
using the proved actual null critical set. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_shifted_gradient_log_fatou (d : ℕ) (hd : 3≤d)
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
        (Real.log ((2*(2 : ℝ)^((d : ℝ)/2))/ρ)*(∫ x,ψ x*density d μ (ρ^2) x)-
          (∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x)))/logScale ρ := by
  let ν := μ.prod (standardGaussian d)
  let Cg : ℝ := 2*(2 : ℝ)^((d : ℝ)/2)
  let Φ : ℝ → Ambient d → ℝ≥0∞ := fun ρ x => ENNReal.ofReal (ψ x)*
    shiftedLogProfile (logScale ρ) (Real.log (Cg/ρ)) ‖gradient (vacancy d μ (ρ^2)) x‖
  let A : ℝ → Ambient d × Ambient d → ℝ≥0∞ := fun ρ p => Φ ρ (movingPoint d ρ p)
  let Q : ℝ → ℝ := fun ρ => (Real.log (Cg/ρ)*(∫ x,ψ x*density d μ (ρ^2) x)-
    (∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x)))/logScale ρ
  let S : Set (Ambient d × Ambient d) := F ×ˢ univ
  let B : Ambient d × Ambient d → ℝ≥0∞ := S.indicator (fun _ => ENNReal.ofReal (s-(d : ℝ)+2))
  have hspos : 0≤s-(d : ℝ)+2 := by
    have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hS : MeasurableSet S := hF.measurableSet.prod MeasurableSet.univ
  have hBint : (∫⁻ p,B p ∂ν)=ENNReal.ofReal ((s-(d : ℝ)+2)*(μ F).toReal) := by
    have hmassS : ν S=μ F := by
      dsimp [ν,S]
      rw [Measure.prod_prod]
      simp only [measure_univ,mul_one]
    change (∫⁻ p,S.indicator (fun _ => ENNReal.ofReal (s-(d : ℝ)+2)) p ∂ν)=_
    rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,hmassS,
      ENNReal.ofReal_mul hspos,ENNReal.ofReal_toReal (measure_ne_top μ F)]
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ ∧ ρ<1 :=
    (show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ from self_mem_nhdsWithin).and
      ((eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds)
  have hPhi (ρ : ℝ) (hρ : 0<ρ) : Measurable (Φ ρ) :=
    measurable_weighted_shifted_gradient_profile d (vacancy d μ (ρ^2)) ψ
      (vacancy_contDiff d hd μ K hK hμ (sq_pos_of_pos hρ)) hψ.continuous.measurable _ _
  have hAm : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),AEMeasurable (A ρ) ν :=
    hsmall.mono fun ρ hρ => ((hPhi ρ hρ.1).comp (movingPoint_continuous d ρ).measurable).aemeasurable
  have hFixed (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) :
      0≤Q ρ ∧ (∫⁻ p,A ρ p ∂ν)=ENNReal.ofReal (Q ρ) := by
    have hv := vacancy_contDiff d hd μ K hK hμ (sq_pos_of_pos hρ)
    have ht : hessianTrace (vacancy d μ (ρ^2))=density d μ (ρ^2) :=
      funext (hessianTrace_vacancy_eq_density d hd μ K hK hμ hU hg₀ hw hsource (sq_pos_of_pos hρ))
    have htrace : ∀ x,0<hessianTrace (vacancy d μ (ρ^2)) x := by
      rw [ht]
      exact density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ)
    have he := extended_log_gradient_integral d (vacancy d μ (ρ^2)) ψ hv htrace hψ hcψ hψn
      (logScale ρ) (Cg/ρ) (logScale_pos hρ hρ1) (by dsimp [Cg];positivity)
      (vacancy_gradient_le_scale d hd μ hU hρ)
    rw [ht] at he
    refine ⟨he.1,?_⟩
    change (∫⁻ p,Φ ρ (movingPoint d ρ p) ∂ν)=_
    rw [←lintegral_density_moving_product d μ hρ (hPhi ρ hρ)]
    exact he.2
  have hpoint : ∀ᵐ p ∂ν,B p≤liminf (fun ρ : ℝ => A ρ p) (𝓝[>] (0 : ℝ)) := by
    apply ae_of_all
    rintro ⟨y,z⟩
    by_cases hy : y∈F
    · have hBval : B (y,z)=ENNReal.ofReal (s-(d : ℝ)+2) :=
        Set.indicator_of_mem (show (y,z)∈S from ⟨hy,mem_univ _⟩) _
      rw [hBval]
      apply ofReal_le_liminf_of_eventually_lower
      intro ε hε
      obtain ⟨C,r₀,hC,hr₀,hgrowth⟩ := hball y hy
      have hm := actual_mark_logarithms d hd μ K hK hμ hmass hU y z hs hsd hC hr₀
        (hcontact y hy) hgrowth ε hε
      filter_upwards [hm,moving_cutoff_eventually_one d ψ y z (hψone y hy)] with ρ hmark hcut
      change ENNReal.ofReal (s-(d : ℝ)+2-ε)≤ENNReal.ofReal (ψ (movingPoint d ρ (y,z)))*
        shiftedLogProfile (logScale ρ) (Real.log (Cg/ρ)) ‖gradient (vacancy d μ (ρ^2)) (movingPoint d ρ (y,z))‖
      rw [hcut,ENNReal.ofReal_one,one_mul]
      exact hmark.2.2
    · have hnot : (y,z)∉S := fun h => hy h.1
      rw [show B (y,z)=0 from Set.indicator_of_notMem hnot _]
      exact bot_le
  have hFatou : ENNReal.ofReal ((s-(d : ℝ)+2)*(μ F).toReal)≤
      liminf (fun ρ : ℝ => ∫⁻ p,A ρ p ∂ν) (𝓝[>] (0 : ℝ)) := by
    rw [←hBint]
    exact (lintegral_mono_ae hpoint).trans (lintegral_liminf_le_of_eventually_aemeasurable A hAm)
  have hEq : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),(∫⁻ p,A ρ p ∂ν)=ENNReal.ofReal (Q ρ) :=
    hsmall.mono fun ρ hρ => (hFixed ρ hρ.1 hρ.2).2
  rw [liminf_congr hEq] at hFatou
  exact eventually_real_lower_of_ofReal_liminf (hsmall.mono fun ρ hρ => (hFixed ρ hρ.1 hρ.2).1) hFatou

end HarmonicMeasure.Heat

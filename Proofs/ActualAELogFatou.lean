module

public import ActualVacancyFatou
public import ActualShiftedGradientFatou

@[expose] public section


/-!
Almost-everywhere forms of the moving-point Fatou bounds. The estimates in `ActualVacancyFatou` and `ActualShiftedGradientFatou` are integrated against the product measure using the full source mass.
-/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_vacancy_log_fatou_ae (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x)
    (hGood : ∀ᵐ y ∂μ,newtonianPotential d μ y=1 ∧ (∀ᶠ x in 𝓝 y,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s-(d : ℝ)+2)*(μ univ).toReal-ε≤
        (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))/logScale ρ := by
  let ν := μ.prod (standardGaussian d)
  let Φ : ℝ → Ambient d → ℝ := fun ρ x => ψ x*((-Real.log (vacancy d μ (ρ^2) x))/logScale ρ)
  let A : ℝ → Ambient d × Ambient d → ℝ := fun ρ p => Φ ρ (movingPoint d ρ p)
  let B : Ambient d × Ambient d → ℝ := fun _ => s-(d : ℝ)+2
  have hspos : 0≤s-(d : ℝ)+2 := by
    have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hB : Integrable B ν := integrable_const _
  have hBn : ∀ᵐ p ∂ν,0≤B p := ae_of_all _ fun _ => hspos
  have hmassν : ν univ=μ univ := by
    dsimp only [ν]
    rw [←univ_prod_univ,Measure.prod_prod]
    simp only [measure_univ,mul_one]
  have hBint : (∫ p,B p ∂ν)=(s-(d : ℝ)+2)*(μ univ).toReal := by
    simp only [B,integral_const,smul_eq_mul,measureReal_def,hmassν]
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
  have hGoodProd : ∀ᵐ p ∂ν,newtonianPotential d μ p.1=1 ∧ (∀ᶠ x in 𝓝 p.1,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball p.1 r)≤ENNReal.ofReal (C*r^s) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := standardGaussian d)).ae hGood
  have hpoint : ∀ᵐ p ∂ν,∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),B p-ε≤A ρ p := by
    filter_upwards [hGoodProd] with p hp
    rcases p with ⟨y,z⟩
    intro ε hε
    obtain ⟨C,r₀,hC,hr₀,hgrowth⟩ := hp.2.2
    have hm := actual_mark_logarithms d hd μ K hK hμ hmass hU y z hs hsd hC hr₀ hp.1 hgrowth ε hε
    have hcut := moving_cutoff_eventually_one d ψ y z hp.2.1
    filter_upwards [hm,hcut] with ρ hmark hcutρ
    change s-(d : ℝ)+2-ε≤ψ (movingPoint d ρ (y,z))*
      ((-Real.log (vacancy d μ (ρ^2) (movingPoint d ρ (y,z))))/logScale ρ)
    rw [hcutρ,one_mul]
    exact hmark.1
  have hbound := fatou_eventually_integral_of_pointwise_lower hAi hAn hB hBn hpoint
  intro ε hε
  filter_upwards [hsmall,hbound ε hε] with ρ hρ hb
  rwa [hBint,(hRep ρ hρ.1 hρ.2).2] at hb


theorem actual_shifted_gradient_log_fatou_ae (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {g₀ : Ambient d → Ambient d} (hg₀ : MemLp g₀ 2 volume)
    (hw : BMCompactPDE.HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g₀)
    (hsource : ∀ φ : Ambient d → ℝ,ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x,φ x ∂μ)=∫ x,inner ℝ (g₀ x) (gradient φ x))
    {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x)
    (hGood : ∀ᵐ y ∂μ,newtonianPotential d μ y=1 ∧ (∀ᶠ x in 𝓝 y,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s-(d : ℝ)+2)*(μ univ).toReal-ε≤
        (Real.log ((2*(2 : ℝ)^((d : ℝ)/2))/ρ)*(∫ x,ψ x*density d μ (ρ^2) x)-
          (∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x)))/logScale ρ := by
  let ν := μ.prod (standardGaussian d)
  let Cg : ℝ := 2*(2 : ℝ)^((d : ℝ)/2)
  let Φ : ℝ → Ambient d → ℝ≥0∞ := fun ρ x => ENNReal.ofReal (ψ x)*
    shiftedLogProfile (logScale ρ) (Real.log (Cg/ρ)) ‖gradient (vacancy d μ (ρ^2)) x‖
  let A : ℝ → Ambient d × Ambient d → ℝ≥0∞ := fun ρ p => Φ ρ (movingPoint d ρ p)
  let Q : ℝ → ℝ := fun ρ => (Real.log (Cg/ρ)*(∫ x,ψ x*density d μ (ρ^2) x)-
    (∫ x,ψ x*(Real.log ‖gradient (vacancy d μ (ρ^2)) x‖*density d μ (ρ^2) x)))/logScale ρ
  let B : Ambient d × Ambient d → ℝ≥0∞ := fun _ => ENNReal.ofReal (s-(d : ℝ)+2)
  have hspos : 0≤s-(d : ℝ)+2 := by
    have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hmassν : ν univ=μ univ := by
    dsimp only [ν]
    rw [←univ_prod_univ,Measure.prod_prod]
    simp only [measure_univ,mul_one]
  have hBint : (∫⁻ p,B p ∂ν)=ENNReal.ofReal ((s-(d : ℝ)+2)*(μ univ).toReal) := by
    simp only [B,lintegral_const,hmassν,
      ENNReal.ofReal_mul hspos,ENNReal.ofReal_toReal (measure_ne_top μ univ)]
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
  have hGoodProd : ∀ᵐ p ∂ν,newtonianPotential d μ p.1=1 ∧ (∀ᶠ x in 𝓝 p.1,ψ x=1) ∧
      ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧ ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball p.1 r)≤ENNReal.ofReal (C*r^s) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := standardGaussian d)).ae hGood
  have hpoint : ∀ᵐ p ∂ν,B p≤liminf (fun ρ : ℝ => A ρ p) (𝓝[>] (0 : ℝ)) := by
    filter_upwards [hGoodProd] with p hp
    rcases p with ⟨y,z⟩
    apply ofReal_le_liminf_of_eventually_lower
    intro ε hε
    obtain ⟨C,r₀,hC,hr₀,hgrowth⟩ := hp.2.2
    have hm := actual_mark_logarithms d hd μ K hK hμ hmass hU y z hs hsd hC hr₀ hp.1 hgrowth ε hε
    filter_upwards [hm,moving_cutoff_eventually_one d ψ y z hp.2.1] with ρ hmark hcut
    change ENNReal.ofReal (s-(d : ℝ)+2-ε)≤ENNReal.ofReal (ψ (movingPoint d ρ (y,z)))*
      shiftedLogProfile (logScale ρ) (Real.log (Cg/ρ)) ‖gradient (vacancy d μ (ρ^2)) (movingPoint d ρ (y,z))‖
    rw [hcut,ENNReal.ofReal_one,one_mul]
    exact hmark.2.2
  have hFatou : ENNReal.ofReal ((s-(d : ℝ)+2)*(μ univ).toReal)≤
      liminf (fun ρ : ℝ => ∫⁻ p,A ρ p ∂ν) (𝓝[>] (0 : ℝ)) := by
    rw [←hBint]
    exact (lintegral_mono_ae hpoint).trans (lintegral_liminf_le_of_eventually_aemeasurable A hAm)
  have hEq : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),(∫⁻ p,A ρ p ∂ν)=ENNReal.ofReal (Q ρ) :=
    hsmall.mono fun ρ hρ => (hFixed ρ hρ.1 hρ.2).2
  rw [liminf_congr hEq] at hFatou
  exact eventually_real_lower_of_ofReal_liminf (hsmall.mono fun ρ hρ => (hFixed ρ hρ.1 hρ.2).1) hFatou


end HarmonicMeasure.Heat

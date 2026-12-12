module

public import ActualVacancyFatou

@[expose] public section


/-! The reverse Fatou estimate in Lemma3.1 for the literal heat density.
Its global logarithmic upper bound is derived from the genuine Gaussian
mass bound; the source growth gives the improved moving-point bound on F. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_localized_density_entropy_upper (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    (F : Set (Ambient d)) (hF : IsCompact F) {s : ℝ}
    (hs : (d : ℝ)-1<s) (hsd : s<(d : ℝ))
    (hcontact : ∀ y∈F,newtonianPotential d μ y=1)
    (hball : ∀ y∈F,∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1)
    (U : Set (Ambient d)) (hψU : tsupport ψ⊆U) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ≤
        ((d : ℝ)-s)*(μ F).toReal+(d : ℝ)*(μ (closure U \ F)).toReal+ε := by
  let ν := μ.prod (standardGaussian d)
  let Φ : ℝ → Ambient d → ℝ := fun ρ x => ψ x*max (Real.log (density d μ (ρ^2) x)/logScale ρ) 0
  let A : ℝ → Ambient d × Ambient d → ℝ := fun ρ p => Φ ρ (movingPoint d ρ p)
  let SF : Set (Ambient d × Ambient d) := F ×ˢ univ
  let SE : Set (Ambient d × Ambient d) := (closure U \ F) ×ˢ univ
  let B : Ambient d × Ambient d → ℝ := SF.indicator (fun _ => (d : ℝ)-s)+SE.indicator (fun _ => (d : ℝ))
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hδ0 : 0≤(d : ℝ)-s := by linarith
  have hSF : MeasurableSet SF := hF.measurableSet.prod MeasurableSet.univ
  have hSE : MeasurableSet SE := (isClosed_closure.measurableSet.diff hF.measurableSet).prod MeasurableSet.univ
  have hB : Integrable B ν := ((integrable_const _).indicator hSF).add ((integrable_const _).indicator hSE)
  have hBupper : ∀ᵐ p ∂ν,B p≤(d : ℝ)+1 := by
    apply ae_of_all
    rintro ⟨y,z⟩
    by_cases hy : y∈F
    · have hnot : (y,z)∉SE := fun h => h.1.2 hy
      simp only [B,Set.indicator_of_mem (show (y,z)∈SF from ⟨hy,mem_univ _⟩),
        Set.indicator_of_notMem hnot,Pi.add_apply,add_zero]
      linarith
    · have hnot : (y,z)∉SF := fun h => hy h.1
      by_cases hU' : y∈closure U
      · simp only [B,Set.indicator_of_notMem hnot,
          Set.indicator_of_mem (show (y,z)∈SE from ⟨⟨hU',hy⟩,mem_univ _⟩),Pi.add_apply,zero_add]
        linarith
      · have hnotE : (y,z)∉SE := fun h => hU' h.1.1
        simp only [B,Set.indicator_of_notMem hnot,Set.indicator_of_notMem hnotE,Pi.add_apply,zero_add]
        linarith
  have integral_indicator_prod_const (E : Set (Ambient d)) (hE : MeasurableSet E) (c : ℝ) :
      (∫ p,(E ×ˢ univ).indicator (fun _ => c) p ∂ν)=c*(μ E).toReal := by
    have hmassE : ν (E ×ˢ univ)=μ E := by
      dsimp [ν]
      rw [Measure.prod_prod]
      simp only [measure_univ,mul_one]
    rw [integral_indicator_const _ (hE.prod MeasurableSet.univ)]
    change (ν (E ×ˢ univ)).toReal*c=_
    rw [hmassE]
    ring
  have hBint : (∫ p,B p ∂ν)=((d : ℝ)-s)*(μ F).toReal+(d : ℝ)*(μ (closure U \ F)).toReal := by
    change (∫ p,SF.indicator (fun _ => (d : ℝ)-s) p+SE.indicator (fun _ => (d : ℝ)) p ∂ν)=_
    rw [integral_add ((integrable_const _).indicator hSF) ((integrable_const _).indicator hSE)]
    exact congrArg₂ (·+·) (integral_indicator_prod_const F hF.measurableSet _)
      (integral_indicator_prod_const (closure U \ F) (isClosed_closure.measurableSet.diff hF.measurableSet) _)
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ ∧ ρ<1 :=
    (show ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ from self_mem_nhdsWithin).and ((eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds)
  have hP (ρ : ℝ) (hρ : 0<ρ) : Continuous (Φ ρ) ∧ (∀ x,0≤Φ ρ x) ∧ HasCompactSupport (Φ ρ) := by
    have hf := (density_contDiff d μ K hK hμ (ρ^2)).continuous
    have hlog := hf.log (fun x => (density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ) x).ne')
    exact ⟨hψ.continuous.mul ((hlog.div_const _).max continuous_const),
      fun x => mul_nonneg (hψn x) (le_max_right _ _),hcψ.mul_right⟩
  have hRep (ρ : ℝ) (hρ : 0<ρ) : Integrable (A ρ) ν ∧
      (∫ x,Φ ρ x*density d μ (ρ^2) x)=∫ p,A ρ p ∂ν := by
    have hpp := hP ρ hρ
    exact integral_density_moving_product_nonneg d μ hρ hpp.1.measurable hpp.2.1
      ((hpp.1.mul (density_contDiff d μ K hK hμ _).continuous).integrable_of_hasCompactSupport hpp.2.2.mul_right)
  have hAi : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Integrable (A ρ) ν :=
    hsmall.mono fun ρ hρ => (hRep ρ hρ.1).1
  have hAupper : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀ᵐ p ∂ν,A ρ p≤(d : ℝ)+1 := by
    filter_upwards [eventually_global_density_log_upper d μ K hK hμ hmass 1 (by norm_num)] with ρ hρ
    apply ae_of_all
    intro p
    have hm : max (Real.log (density d μ (ρ^2) (movingPoint d ρ p))/logScale ρ) 0≤(d : ℝ)+1 :=
      max_le (hρ _) (by linarith)
    exact (mul_le_of_le_one_left (le_max_right _ _) (hψle _)).trans hm
  have hpoint : ∀ᵐ p ∂ν,∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),A ρ p≤B p+ε := by
    apply ae_of_all
    rintro ⟨y,z⟩ ε hε
    by_cases hy : y∈F
    · obtain ⟨C,r₀,hC,hr₀,hgrowth⟩ := hball y hy
      have hm := actual_mark_logarithms d hd μ K hK hμ hmass hU y z hs hsd hC hr₀
        (hcontact y hy) hgrowth ε hε
      filter_upwards [hm] with ρ hmark
      have hmax : max (Real.log (density d μ (ρ^2) (movingPoint d ρ (y,z)))/logScale ρ) 0≤(d : ℝ)-s+ε :=
        max_le hmark.2.1 (by linarith)
      have hnot : (y,z)∉SE := fun h => h.1.2 hy
      simp only [B,Set.indicator_of_mem (show (y,z)∈SF from ⟨hy,mem_univ _⟩),
        Set.indicator_of_notMem hnot,Pi.add_apply,add_zero]
      exact (mul_le_of_le_one_left (le_max_right _ _) (hψle _)).trans hmax
    · have hnotF : (y,z)∉SF := fun h => hy h.1
      by_cases hyU : y∈closure U
      · filter_upwards [eventually_global_density_log_upper d μ K hK hμ hmass ε hε] with ρ hρ
        have hmax : max (Real.log (density d μ (ρ^2) (movingPoint d ρ (y,z)))/logScale ρ) 0≤(d : ℝ)+ε :=
          max_le (hρ _) (by linarith)
        simp only [B,Set.indicator_of_notMem hnotF,
          Set.indicator_of_mem (show (y,z)∈SE from ⟨⟨hyU,hy⟩,mem_univ _⟩),Pi.add_apply,zero_add]
        exact (mul_le_of_le_one_left (le_max_right _ _) (hψle _)).trans hmax
      · have hnotE : (y,z)∉SE := fun h => hyU h.1.1
        filter_upwards [moving_cutoff_eventually_zero d ψ U hψU y z hyU] with ρ hcut
        simp only [B,Set.indicator_of_notMem hnotF,Set.indicator_of_notMem hnotE,
          Pi.add_apply,zero_add,A,Φ,hcut,zero_mul]
        exact hε.le
  have hfatou := reverse_fatou_eventually_integral_upper hAi hAupper hB hBupper hpoint
  intro ε hε
  filter_upwards [hsmall,hfatou ε hε] with ρ hρ hb
  rw [hBint] at hb
  apply le_trans ?_ hb
  rw [←(hRep ρ hρ.1).2,←integral_div]
  have hf := (density_contDiff d μ K hK hμ (ρ^2)).continuous
  have hlog := hf.log (fun x => (density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ.1) x).ne')
  have hcLeft : HasCompactSupport (fun x => (ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ) := by
    have heq : (fun x => (ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ)=
        (fun x => ψ x*((density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ)) := by
      funext x
      ring
    rw [heq]
    exact hcψ.mul_right
  have hleft : Integrable (fun x => (ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))/logScale ρ) :=
    (((hψ.continuous.mul hf).mul hlog).div_const _).integrable_of_hasCompactSupport hcLeft
  have hright : Integrable (fun x => Φ ρ x*density d μ (ρ^2) x) :=
    ((hP ρ hρ.1).1.mul hf).integrable_of_hasCompactSupport (hP ρ hρ.1).2.2.mul_right
  apply integral_mono hleft hright
  intro x
  have hf0 := (density_pos d μ K hK hμ hmass (sq_pos_of_pos hρ.1) x).le
  have hm := mul_le_mul_of_nonneg_left (le_max_left (Real.log (density d μ (ρ^2) x)/logScale ρ) 0)
    (mul_nonneg (hψn x) hf0)
  dsimp [Φ]
  convert hm using 1 <;> ring

end HarmonicMeasure.Heat

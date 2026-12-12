module

public import HeatLogDomination
public import IntegrableReverseFatou
public import StandardGaussianPolynomialMoments
public import GaussianMovingTest

@[expose] public section


/-! Actual reverse-Fatou estimate on the paper's moving Gaussian marks.
The product-measure integrability and Gaussian-integrable dominator are
proved, and the pointwise upper limit is derived from actual local ball
mass ratios. No desired integral asymptotic is a premise. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Analytic
open scoped Topology ENNReal InnerProductSpace ContDiff
namespace HarmonicMeasure.Heat

theorem actual_vacancy_log_reverse_fatou (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) (hU : ∀ x,newtonianPotential d μ x≤1)
    {s : ℝ} (hLocal : ∀ᵐ y ∂μ,Tendsto (localLogRatio μ y) (𝓝[>] (0 : ℝ)) (𝓝 s))
    (C : ℝ) (hC : 0≤C)
    (hDom : ∀ y∈K,∀ (z : Ambient d) (ρ : ℝ),0<ρ → ρ<1 → 1≤logScale ρ →
      (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤C*(1+‖z‖^2))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈K,∀ᶠ x in 𝓝 y,ψ x=1) :
    ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))/logScale ρ≤
        (s-(d : ℝ)+2)*(μ univ).toReal+ε := by
  let ν := μ.prod (standardGaussian d)
  let Φ : ℝ → Ambient d → ℝ := fun ρ x => ψ x*((-Real.log (vacancy d μ (ρ^2) x))/logScale ρ)
  let F : ℝ → Ambient d × Ambient d → ℝ := fun ρ p => Φ ρ (movingPoint d ρ p)
  let c := s-(d : ℝ)+2
  let G : Ambient d × Ambient d → ℝ := fun _ => c
  let D0 := C+|c|+1
  let D : Ambient d × Ambient d → ℝ := fun p => D0*(1+‖p.2‖^2)
  have hD0 : 0≤D0 := by dsimp only [D0];positivity
  have hG : Integrable G ν := integrable_const _
  have hD : Integrable D ν := by
    have hi := (integrable_const (1 : ℝ) : Integrable (fun _ : Ambient d => (1 : ℝ)) μ).mul_prod
      (HarmonicMeasure.Annular.standardGaussian_one_add_norm_sq_integrable d)
    simpa only [one_mul] using hi.const_mul D0
  have hGD : ∀ᵐ p ∂ν,G p≤D p := ae_of_all _ fun p => by
    have hc : c≤D0 := (le_abs_self c).trans (by dsimp only [D0];linarith)
    have hm := mul_le_mul_of_nonneg_left (show 1≤1+‖p.2‖^2 by linarith only [sq_nonneg ‖p.2‖]) hD0
    change c≤D0*(1+‖p.2‖^2)
    nlinarith only [hc,hm]
  have hνmass : ν univ=μ univ := by
    have he : (univ : Set (Ambient d × Ambient d))=univ ×ˢ univ := by ext p;simp
    rw [he]
    dsimp only [ν]
    rw [Measure.prod_prod]
    simp only [measure_univ,mul_one]
  have hGint : (∫ p,G p ∂ν)=c*(μ univ).toReal := by
    rw [integral_const]
    change (ν univ).toReal*c=c*(μ univ).toReal
    rw [hνmass,mul_comm]
  have hSmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ ∧ ρ<1 ∧ 1≤logScale ρ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds,
      logScale_tendsto.eventually (eventually_ge_atTop 1)] with ρ hρ hρ1 hL
    exact ⟨hρ,hρ1,hL⟩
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
      Integrable (F ρ) ν ∧ (∫ p,F ρ p ∂ν)=
        (∫ x,ψ x*density d μ (ρ^2) x*(-Real.log (vacancy d μ (ρ^2) x)))/logScale ρ := by
    have hP := hPhi ρ hρ hρ1
    have hi : Integrable (fun x => Φ ρ x*density d μ (ρ^2) x) :=
      (hP.1.mul (density_contDiff d μ K hK hμ _).continuous).integrable_of_hasCompactSupport hP.2.2.mul_right
    have hr := integral_density_moving_product_nonneg d μ hρ hP.1.measurable hP.2.1 hi
    refine ⟨hr.1,?_⟩
    change (∫ p,Φ ρ (movingPoint d ρ p) ∂ν)=_
    rw [←hr.2,←integral_div]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [Φ];ring
  have hFi : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),Integrable (F ρ) ν :=
    hSmall.mono fun ρ hρ => (hRep ρ hρ.1 hρ.2.1).1
  have hKAE : ∀ᵐ y ∂μ,y∈K := ae_iff.mpr hμ
  have hKProd : ∀ᵐ p ∂ν,p.1∈K := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := standardGaussian d)).ae hKAE
  have hUpper : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),∀ᵐ p ∂ν,F ρ p≤D p := by
    filter_upwards [hSmall] with ρ hρ
    filter_upwards [hKProd] with p hp
    have hRaw := hDom p.1 hp p.2 ρ hρ.1 hρ.2.1 hρ.2.2
    have hPos := vacancy_pos_le_one d hd μ K hK hμ hmass hU (sq_pos_of_pos hρ.1) (movingPoint d ρ p)
    have hN : 0≤(-Real.log (vacancy d μ (ρ^2) (movingPoint d ρ p)))/logScale ρ :=
      div_nonneg (neg_nonneg.mpr (Real.log_nonpos hPos.1.le hPos.2)) (logScale_pos hρ.1 hρ.2.1).le
    have hCut := mul_le_mul_of_nonneg_right (hψle (movingPoint d ρ p)) hN
    have hCoeff := mul_le_mul_of_nonneg_right (show C≤D0 by dsimp only [D0];linarith only [abs_nonneg c])
      (show 0≤1+‖p.2‖^2 by positivity)
    change ψ (movingPoint d ρ p)*((-Real.log (vacancy d μ (ρ^2) (movingPoint d ρ p)))/logScale ρ)≤D0*(1+‖p.2‖^2)
    change (-Real.log (vacancy d μ (ρ^2) (movingPoint d ρ p)))/logScale ρ≤C*(1+‖p.2‖^2) at hRaw
    nlinarith only [hRaw,hCut,hCoeff]
  have hLocalProd : ∀ᵐ p ∂ν,Tendsto (localLogRatio μ p.1) (𝓝[>] (0 : ℝ)) (𝓝 s) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := standardGaussian d)).ae hLocal
  have hBallProd : ∀ᵐ p ∂ν,∀ r : ℝ,0<r → 0<μ (Metric.ball p.1 r) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := standardGaussian d)).ae (ae_ball_mass_positive μ)
  have hPoint : ∀ᵐ p ∂ν,∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),F ρ p≤G p+ε := by
    filter_upwards [hLocalProd,hKProd,hBallProd] with p hp hKp hBallp
    intro ε hε
    have hLocalUpper := eventually_vacancy_negativeLog_upper_of_local_dimension d hd μ K hK hμ hU hmass p.1 p.2
      (fun r hr => ENNReal.toReal_pos (hBallp r hr).ne' (measure_ne_top μ _)) hp ε hε
    have hCut := moving_cutoff_eventually_one d ψ p.1 p.2 (hψone p.1 hKp)
    filter_upwards [hLocalUpper,hCut] with ρ hUp hCutρ
    change ψ (movingPoint d ρ p)*((-Real.log (vacancy d μ (ρ^2) (movingPoint d ρ p)))/logScale ρ)≤c+ε
    rw [hCutρ,one_mul]
    exact hUp
  have hFatou := reverse_fatou_eventually_integral_upper_of_integrable_dominator hFi hUpper hD hG hGD hPoint
  intro ε hε
  filter_upwards [hSmall,hFatou ε hε] with ρ hρ hFρ
  rwa [hGint,(hRep ρ hρ.1 hρ.2.1).2] at hFρ

end HarmonicMeasure.Heat

module

public import HeatBallLower
public import LogarithmicRates
public import HarmonicMeasure.MeasureLocalDimension

@[expose] public section


/-! Actual logarithmic consequence of the moving-ball heat lower bound.
The local dimension ratio is the genuine logarithm of actual ball masses.
No pointwise log or reverse-Fatou estimate is assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal InnerProductSpace
namespace HarmonicMeasure.Heat

theorem moving_heat_floor_log (d : ℕ) {ρ m : ℝ} (hρ : 0<ρ) (hm : 0<m) (z : Ambient d) :
    Real.log ((ρ^2/2)*((4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*
      Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)*m))=
      (2-(d : ℝ))*Real.log ρ-(Real.log 2+((d : ℝ)/2)*Real.log (4*Real.pi))-
        (1+Real.sqrt 2*‖z‖)^2/2+Real.log m := by
  have hR : 0<ρ^2 := sq_pos_of_pos hρ
  have hB : 0<4*Real.pi*(ρ^2) := by positivity
  have hP : 0<(4*Real.pi*(ρ^2))^(-(d : ℝ)/2) := Real.rpow_pos_of_pos hB _
  have hE : 0<Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2) := Real.exp_pos _
  rw [Real.log_mul (div_pos hR (by norm_num)).ne' (mul_pos (mul_pos hP hE) hm).ne',
    Real.log_mul (mul_pos hP hE).ne' hm.ne',Real.log_mul hP.ne' hE.ne',
    Real.log_div hR.ne' (by norm_num),Real.log_rpow hB,
    Real.log_mul (by positivity : 4*Real.pi≠0) hR.ne',Real.log_exp]
  norm_num only [Real.log_pow,Nat.cast_ofNat]
  <;> ring

theorem vacancy_negativeLog_upper_from_ball (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hU : ∀ x,newtonianPotential d μ x≤1) (hmass : 0<μ univ)
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (y z : Ambient d) (hBall : 0<(μ (Metric.ball y ρ)).toReal) :
    (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤
      localLogRatio μ y ρ-((d : ℝ)-2)+
        (Real.log 2+((d : ℝ)/2)*Real.log (4*Real.pi)+(1+Real.sqrt 2*‖z‖)^2/2)/logScale ρ := by
  have hLower := vacancy_lower_on_moving_ball d hd μ K hK hμ hU hρ y z
  have hFloor : 0<(ρ^2/2)*((4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*
      Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)*(μ (Metric.ball y ρ)).toReal) := by positivity
  have hLog := Real.log_le_log hFloor hLower
  rw [moving_heat_floor_log d hρ hBall z] at hLog
  have hL : 0<logScale ρ := logScale_pos hρ hρ1
  have hLogρ : Real.log ρ≠0 := (Real.log_neg hρ hρ1).ne
  have hProduct : localLogRatio μ y ρ*logScale ρ= -Real.log ((μ (Metric.ball y ρ)).toReal) := by
    dsimp only [localLogRatio]
    rw [logScale_eq_neg_log]
    field_simp
    <;> ring
  have hNumer : -Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z))≤
      (localLogRatio μ y ρ-((d : ℝ)-2))*logScale ρ+
        (Real.log 2+((d : ℝ)/2)*Real.log (4*Real.pi)+(1+Real.sqrt 2*‖z‖)^2/2) := by
    rw [logScale_eq_neg_log] at hProduct ⊢
    nlinarith only [hLog,hProduct]
  have h := div_le_div_of_nonneg_right hNumer hL.le
  convert! h using 1
  field_simp
  <;> ring

theorem eventually_vacancy_negativeLog_upper_of_local_dimension (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hU : ∀ x,newtonianPotential d μ x≤1) (hmass : 0<μ univ)
    (y z : Ambient d) (hBall : ∀ r : ℝ,0<r → 0<(μ (Metric.ball y r)).toReal)
    {s : ℝ} (hLocal : Tendsto (localLogRatio μ y) (𝓝[>] (0 : ℝ)) (𝓝 s)) :
    ∀ η : ℝ,0<η → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤s-(d : ℝ)+2+η := by
  let C := Real.log 2+((d : ℝ)/2)*Real.log (4*Real.pi)+(1+Real.sqrt 2*‖z‖)^2/2
  have hError := logScale_tendsto.const_div_atTop C
  have hLimit : Tendsto (fun ρ => localLogRatio μ y ρ-((d : ℝ)-2)+C/logScale ρ)
      (𝓝[>] (0 : ℝ)) (𝓝 (s-((d : ℝ)-2))) := by
    simpa only [add_zero] using (hLocal.sub_const ((d : ℝ)-2)).add hError
  intro η hη
  have hSmall := hLimit.eventually (gt_mem_nhds (show s-((d : ℝ)-2)<s-((d : ℝ)-2)+η by linarith))
  have hρSmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ρ<1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ)<1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hSmall,hρSmall,self_mem_nhdsWithin] with ρ hS hρ1 hρ
  have h := vacancy_negativeLog_upper_from_ball d hd μ K hK hμ hU hmass hρ hρ1 y z (hBall ρ hρ)
  change (-Real.log (vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)))/logScale ρ≤
    localLogRatio μ y ρ-((d : ℝ)-2)+C/logScale ρ at h
  have hh := h.trans hS.le
  convert! hh using 1 <;> ring

end HarmonicMeasure.Heat

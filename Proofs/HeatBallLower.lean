module

public import HeatTailSemigroup
public import HeatPositivity

@[expose] public section


/-! Literal Gaussian lower bounds used in manuscript Lemma4.1 (heatdim).
The lower bound is integrated against the actual source on a metric ball.
The vacancy bound comes from its actual finite-time decomposition, with
no assumed heat lower estimate or dimensional conclusion. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal InnerProductSpace
namespace HarmonicMeasure.Heat

theorem kernel_lower_on_moving_ball (d : ℕ) {ρ b : ℝ} (hρ : 0<ρ)
    (hb : ρ^2/2≤b) (hb1 : b≤ρ^2) (y z y' : Ambient d) (hy' : y'∈Metric.ball y ρ) :
    (4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)≤
      kernel d b (y+(Real.sqrt 2*ρ) • z-y') := by
  let C := 1+Real.sqrt 2*‖z‖
  have hC : 0≤C := by dsimp [C];positivity
  have hbPos : 0<b := lt_of_lt_of_le (by positivity : 0<ρ^2/2) hb
  have hDist : ‖y-y'‖≤ρ := by
    have hh : ‖y'-y‖<ρ := by simpa only [Metric.mem_ball,dist_eq_norm] using hy'
    rw [norm_sub_rev]
    exact hh.le
  have hNorm : ‖y+(Real.sqrt 2*ρ) • z-y'‖≤ρ*C := by
    calc
      _=‖(y-y')+(Real.sqrt 2*ρ) • z‖ := by congr 1;abel
      _≤‖y-y'‖+‖(Real.sqrt 2*ρ) • z‖ := norm_add_le _ _
      _≤ρ+(Real.sqrt 2*ρ)*‖z‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hρ)]
        exact add_le_add hDist le_rfl
      _=ρ*C := by dsimp only [C];ring
  have hSq : ‖y+(Real.sqrt 2*ρ) • z-y'‖^2≤ρ^2*C^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hNorm)
      (show 0≤ρ*C+‖y+(Real.sqrt 2*ρ) • z-y'‖ by positivity)
    nlinarith only [hh]
  have hBC := mul_le_mul_of_nonneg_right (show ρ^2≤2*b by linarith only [hb]) (sq_nonneg C)
  have hRatio : ‖y+(Real.sqrt 2*ρ) • z-y'‖^2/(4*b)≤C^2/2 := by
    apply (div_le_iff₀ (by positivity : 0<4*b)).mpr
    nlinarith only [hSq,hBC]
  have hExp : Real.exp (-C^2/2)≤Real.exp (-‖y+(Real.sqrt 2*ρ) • z-y'‖^2/(4*b)) := by
    apply Real.exp_le_exp.mpr
    simpa only [neg_div] using neg_le_neg hRatio
  have hPref := Real.rpow_le_rpow_of_nonpos (by positivity : 0<4*Real.pi*b)
    (mul_le_mul_of_nonneg_left hb1 (by positivity : 0≤4*Real.pi))
    (show -(d : ℝ)/2≤0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
  exact mul_le_mul hPref hExp (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)

theorem density_lower_on_moving_ball (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {ρ b : ℝ} (hρ : 0<ρ) (hb : ρ^2/2≤b) (hb1 : b≤ρ^2) (y z : Ambient d) :
    (4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)*(μ (Metric.ball y ρ)).toReal≤
      density d μ b (y+(Real.sqrt 2*ρ) • z) := by
  let A := (4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)
  let x := y+(Real.sqrt 2*ρ) • z
  have hbPos : 0<b := lt_of_lt_of_le (by positivity : 0<ρ^2/2) hb
  have hi := density_integrand_integrable d μ K hK hμ b x
  have hFloor : (∫ y' in Metric.ball y ρ,A ∂μ)≤∫ y' in Metric.ball y ρ,kernel d b (x-y') ∂μ := by
    apply integral_mono_ae (integrable_const A) hi.integrableOn
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y' hy'
    exact kernel_lower_on_moving_ball d hρ hb hb1 y z y' hy'
  have hTotal : (∫ y' in Metric.ball y ρ,kernel d b (x-y') ∂μ)≤density d μ b x :=
    setIntegral_le_integral hi (ae_of_all _ (fun y' => (kernel_pos d hbPos (x-y')).le))
  have hConst : (∫ y' in Metric.ball y ρ,A ∂μ)=A*(μ (Metric.ball y ρ)).toReal := by
    rw [integral_const]
    simp only [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
    ring
  rw [hConst] at hFloor
  exact hFloor.trans hTotal

theorem density_interval_le_vacancy (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hU : ∀ x,newtonianPotential d μ x≤1) {σ τ : ℝ} (hσ : 0<σ) (hστ : σ≤τ) (x : Ambient d) :
    (∫ b in σ..τ,density d μ b x)≤vacancy d μ τ x := by
  have hi := regularizedPotential_toReal_sub_eq_integral d hd μ K hK hμ hσ hστ x
  have hTail : regularizedPotential d μ σ x≤1 := (regularizedPotential_le d hd μ hσ.le x).trans (hU x)
  have hReal := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠⊤) hTail
  simp only [ENNReal.toReal_one] at hReal
  unfold vacancy
  linarith only [hi.2,hReal]

theorem vacancy_lower_on_moving_ball (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hU : ∀ x,newtonianPotential d μ x≤1) {ρ : ℝ} (hρ : 0<ρ) (y z : Ambient d) :
    (ρ^2/2)*((4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)*
      (μ (Metric.ball y ρ)).toReal)≤vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z) := by
  let x := y+(Real.sqrt 2*ρ) • z
  let A := (4*Real.pi*(ρ^2))^(-(d : ℝ)/2)*Real.exp (-(1+Real.sqrt 2*‖z‖)^2/2)*
    (μ (Metric.ball y ρ)).toReal
  have hσ : 0<ρ^2/2 := by positivity
  have hστ : ρ^2/2≤ρ^2 := by nlinarith only [sq_nonneg ρ]
  have hi := (regularizedPotential_toReal_sub_eq_integral d hd μ K hK hμ hσ hστ x).1
  have hLower : (∫ b in ρ^2/2..ρ^2,A)≤∫ b in ρ^2/2..ρ^2,density d μ b x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hστ intervalIntegrable_const hi
    intro b hb
    exact density_lower_on_moving_ball d μ K hK hμ hρ hb.1.le hb.2.le y z
  have hVacancy := density_interval_le_vacancy d hd μ K hK hμ hU hσ hστ x
  rw [intervalIntegral.integral_const] at hLower
  simp only [smul_eq_mul] at hLower
  change (ρ^2/2)*A≤vacancy d μ (ρ^2) x
  nlinarith only [hLower,hVacancy]

end HarmonicMeasure.Heat

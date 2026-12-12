module

public import HeatBallGrowth
public import HeatTimeIntegration
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section


/-! Actual heat rates from genuine small-radius source-ball estimates and
potential contact. The auxiliary all-radius constant is constructed from
the given local bound and the finite total source mass. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem exists_all_radius_ball_growth (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (x : Ambient d) {s C r₀ : ℝ} (hs : 0<s) (hC : 0≤C) (hr₀ : 0<r₀)
    (hball : ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s)) :
    ∃ D : ℝ,0<D ∧ ∀ r : ℝ,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (D*r^s) := by
  let M := (μ univ).toReal
  let D := C+M/r₀^s+1
  have hM : 0≤M := ENNReal.toReal_nonneg
  have hrpow : 0<r₀^s := Real.rpow_pos_of_pos hr₀ _
  have hD : 0<D := by dsimp [D];positivity
  refine ⟨D,hD,?_⟩
  intro r hr
  by_cases hsmall : r<r₀
  · have hCD : C≤D := by
      have hq : 0≤M/r₀^s := by positivity
      dsimp [D]
      linarith
    exact (hball r hr hsmall).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg hr.le _)))
  · have hrad : r₀^s≤r^s := Real.rpow_le_rpow hr₀.le (le_of_not_gt hsmall) hs.le
    have hMD : M≤D*r^s := by
      calc
        M=(M/r₀^s)*r₀^s := by field_simp
        _≤(M/r₀^s)*r^s := mul_le_mul_of_nonneg_left hrad (by positivity)
        _≤D*r^s := mul_le_mul_of_nonneg_right (by dsimp [D];linarith) (Real.rpow_nonneg hr.le _)
    calc
      μ (Metric.ball x r)≤μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal M := (ENNReal.ofReal_toReal (measure_ne_top μ univ)).symm
      _≤_ := ENNReal.ofReal_le_ofReal hMD

def ballHeatConstant (d : ℕ) (s C : ℝ) : ℝ :=
  C*(4*Real.pi)^(-(d : ℝ)/2)*(4 : ℝ)^(s/2)*Real.Gamma (s/2+1)

theorem ballHeatConstant_nonneg (d : ℕ) {s C : ℝ} (hs : 0<s) (hC : 0≤C) :
    0≤ballHeatConstant d s C := by
  have hγ := Real.Gamma_pos_of_pos (by linarith : 0<s/2+1)
  unfold ballHeatConstant
  positivity

theorem density_le_time_rpow_of_ball_growth (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t s C : ℝ} (ht : 0<t) (hs : 0<s) (hC : 0≤C) (x : Ambient d)
    (hball : ∀ r : ℝ,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s)) :
    density d μ t x≤ballHeatConstant d s C*t^((s-(d : ℝ))/2) := by
  have h := density_le_of_ball_growth d μ ht hs hC x hball
  have heq : C*(4*Real.pi*t)^(-(d : ℝ)/2)*(4*t)^(s/2)*Real.Gamma (s/2+1)=
      ballHeatConstant d s C*t^((s-(d : ℝ))/2) := by
    rw [Real.mul_rpow (by positivity : 0≤4*Real.pi) ht.le,
      Real.mul_rpow (by norm_num : (0 : ℝ)≤4) ht.le]
    have hp : t^(-(d : ℝ)/2)*t^(s/2)=t^((s-(d : ℝ))/2) := by
      rw [←Real.rpow_add ht]
      congr 1
      ring
    calc
      _ = ballHeatConstant d s C*(t^(-(d : ℝ)/2)*t^(s/2)) := by unfold ballHeatConstant;ring
      _ = _ := by rw [hp]
  rwa [heq] at h

theorem vacancy_le_time_rpow_at_contact (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {t s C : ℝ}
    (ht : 0<t) (hs : 0<s) (hsd : (d : ℝ)-2<s) (hC : 0≤C) (x : Ambient d)
    (hcontact : newtonianPotential d μ x=1)
    (hball : ∀ r : ℝ,0<r → μ (Metric.ball x r)≤ENNReal.ofReal (C*r^s)) :
    vacancy d μ t x≤
      (ballHeatConstant d s C/((s-(d : ℝ))/2+1))*t^((s-(d : ℝ))/2+1) := by
  let a : ℝ := (s-(d : ℝ))/2
  let D : ℝ := ballHeatConstant d s C
  have ha : -1<a := by dsimp [a];linarith
  have hapos : 0<a+1 := by linarith
  have hU : newtonianPotential d μ x≠∞ := by rw [hcontact];simp
  have hI := density_short_time_integrable d hd μ ht.le x hU
  have hP : IntervalIntegrable (fun b : ℝ => b^a) volume 0 t := intervalIntegral.intervalIntegrable_rpow' ha
  have hbound : (∫ b in Ioc (0 : ℝ) t,density d μ b x)≤∫ b in Ioc (0 : ℝ) t,D*b^a := by
    apply integral_mono_ae hI (hP.const_mul D).1
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    exact density_le_time_rpow_of_ball_growth d μ hb.1 hs hC x hball
  rw [vacancy_eq_short_time_integral_at_contact d hd μ ht.le x hcontact]
  calc
    _≤∫ b in Ioc (0 : ℝ) t,D*b^a := hbound
    _ = D*(∫ b in (0 : ℝ)..t,b^a) := by
      rw [integral_const_mul,intervalIntegral.integral_of_le ht.le]
    _ = D*(t^(a+1)/(a+1)) := by
      rw [integral_rpow (Or.inl ha),Real.zero_rpow hapos.ne']
      simp only [sub_zero]
    _ = _ := by dsimp [a,D];ring

end HarmonicMeasure.Heat

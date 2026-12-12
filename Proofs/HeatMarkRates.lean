module

public import HeatGrowthRates

@[expose] public section


/-! The manuscript's three actual translated mark estimates. One constant
is chosen before every positive rho. Source-ball growth and potential
contact, rather than desired heat estimates, are the hypotheses. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal InnerProductSpace
namespace HarmonicMeasure.Heat

theorem two_square_rpow {ρ : ℝ} (hρ : 0<ρ) (p : ℝ) :
    (2*ρ^2)^p=(2 : ℝ)^p*ρ^(2*p) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ)≤2) (sq_nonneg ρ)]
  congr 1
  simpa only [Nat.cast_ofNat] using (Real.rpow_natCast_mul hρ.le 2 p).symm

theorem translated_mark_rates_of_ball_growth (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x,newtonianPotential d μ x≤1) (y z : Ambient d)
    {s C : ℝ} (hs : 0<s) (hsd : (d : ℝ)-2<s) (hC : 0≤C)
    (hcontact : newtonianPotential d μ y=1)
    (hball : ∀ r : ℝ,0<r → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∃ M : ℝ,0<M ∧ ∀ ρ : ℝ,0<ρ →
      density d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤M*ρ^(s-(d : ℝ)) ∧
      vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤M*ρ^(s-(d : ℝ)+2) ∧
      ‖gradient (vacancy d μ (ρ^2)) (y+(Real.sqrt 2*ρ) • z)‖≤M*ρ^(s-(d : ℝ)+1) := by
  let a : ℝ := (s-(d : ℝ))/2
  let p : ℝ := a+1
  let D : ℝ := ballHeatConstant d s C
  let K : ℝ := (2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2)
  let L : ℝ := 2*(2 : ℝ)^((d : ℝ)/2)*Real.exp (3*‖z‖^2/4)
  let Cf : ℝ := K*D*(2 : ℝ)^a
  let Cv : ℝ := K*(D/p)*(2 : ℝ)^p
  let Cg : ℝ := L*(D/p)*(2 : ℝ)^p
  let M : ℝ := 1+Cf+Cv+Cg
  have hp : 0<p := by dsimp [p,a];linarith
  have hD : 0≤D := ballHeatConstant_nonneg d hs hC
  have hK : 0≤K := by dsimp [K];positivity
  have hL : 0≤L := by dsimp [L];positivity
  have hCf : 0≤Cf := by dsimp [Cf];positivity
  have hCv : 0≤Cv := by dsimp [Cv];positivity
  have hCg : 0≤Cg := by dsimp [Cg];positivity
  have hM : 0<M := by dsimp [M];linarith
  have hfM : Cf≤M := by dsimp [M];linarith
  have hvM : Cv≤M := by dsimp [M];linarith
  have hgM : Cg≤M := by dsimp [M];linarith
  refine ⟨M,hM,?_⟩
  intro ρ hρ
  have htime : 0<2*ρ^2 := by positivity
  have hfbase : density d μ (2*ρ^2) y≤D*(2*ρ^2)^a :=
    density_le_time_rpow_of_ball_growth d μ htime hs hC y hball
  have hvbase : vacancy d μ (2*ρ^2) y≤(D/p)*(2*ρ^2)^p :=
    vacancy_le_time_rpow_at_contact d hd μ htime hs hsd hC y hcontact hball
  have hf : density d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤Cf*ρ^(s-(d : ℝ)) := by
    have hb := (density_mark_translation_bound d μ hρ y z).trans
      (mul_le_mul_of_nonneg_left hfbase hK)
    have heq : K*(D*(2*ρ^2)^a)=Cf*ρ^(s-(d : ℝ)) := by
      rw [two_square_rpow hρ,show 2*a=s-(d : ℝ) by dsimp [a];ring]
      dsimp [Cf]
      ring
    rwa [heq] at hb
  have hv : vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤Cv*ρ^(s-(d : ℝ)+2) := by
    have hb := (vacancy_mark_translation_bound d hd μ hU hρ y z).trans
      (mul_le_mul_of_nonneg_left hvbase hK)
    have heq : K*((D/p)*(2*ρ^2)^p)=Cv*ρ^(s-(d : ℝ)+2) := by
      rw [two_square_rpow hρ,show 2*p=s-(d : ℝ)+2 by dsimp [p,a];ring]
      dsimp [Cv]
      ring
    rwa [heq] at hb
  have hg : ‖gradient (vacancy d μ (ρ^2)) (y+(Real.sqrt 2*ρ) • z)‖≤Cg*ρ^(s-(d : ℝ)+1) := by
    have hb := (vacancy_gradient_mark_translation_bound d hd μ hU hρ y z).trans
      (mul_le_mul_of_nonneg_left hvbase (div_nonneg hL hρ.le))
    have hquot : ρ^(s-(d : ℝ)+2)/ρ=ρ^(s-(d : ℝ)+1) := by
      calc
        _ = ρ^(s-(d : ℝ)+2)/ρ^(1 : ℝ) := by rw [Real.rpow_one]
        _ = ρ^((s-(d : ℝ)+2)-1) := (Real.rpow_sub hρ _ _).symm
        _ = _ := by congr 1;ring
    have heq : (L/ρ)*((D/p)*(2*ρ^2)^p)=Cg*ρ^(s-(d : ℝ)+1) := by
      rw [two_square_rpow hρ,show 2*p=s-(d : ℝ)+2 by dsimp [p,a];ring]
      calc
        _ = Cg*(ρ^(s-(d : ℝ)+2)/ρ) := by dsimp [Cg];ring
        _ = _ := by rw [hquot]
    rwa [heq] at hb
  exact ⟨hf.trans (mul_le_mul_of_nonneg_right hfM (Real.rpow_nonneg hρ.le _)),
    hv.trans (mul_le_mul_of_nonneg_right hvM (Real.rpow_nonneg hρ.le _)),
    hg.trans (mul_le_mul_of_nonneg_right hgM (Real.rpow_nonneg hρ.le _))⟩

/-- The source version of (mark), with exactly the manuscript range of s
and its genuine sufficiently-small-radius ball assumption. -/
theorem actual_mark_rates (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x,newtonianPotential d μ x≤1) (y z : Ambient d)
    {s C r₀ : ℝ} (hs : (d : ℝ)-1<s) (_hsd : s<(d : ℝ)) (hC : 0≤C) (hr₀ : 0<r₀)
    (hcontact : newtonianPotential d μ y=1)
    (hball : ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^s)) :
    ∃ M : ℝ,0<M ∧ ∀ ρ : ℝ,0<ρ →
      density d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤M*ρ^(s-(d : ℝ)) ∧
      vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤M*ρ^(s-(d : ℝ)+2) ∧
      ‖gradient (vacancy d μ (ρ^2)) (y+(Real.sqrt 2*ρ) • z)‖≤M*ρ^(s-(d : ℝ)+1) := by
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hs0 : 0<s := by linarith
  obtain ⟨D,hD,hDb⟩ := exists_all_radius_ball_growth d μ y hs0 hC hr₀ hball
  exact translated_mark_rates_of_ball_growth d hd μ hU y z hs0 (by linarith) hD.le hcontact hDb

end HarmonicMeasure.Heat

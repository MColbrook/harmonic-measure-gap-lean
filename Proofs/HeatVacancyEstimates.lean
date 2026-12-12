module

public import HeatBoundedGradient

@[expose] public section


/-! The paper's literal vacancy datum and the translated heat/gradient
estimates for the actual finite Newtonian source. No heat estimates are
assumed as fields of a surrogate function. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

def vacancyDatum (d : ℕ) (μ : Measure (Ambient d)) (y : Ambient d) : ℝ :=
  1-(newtonianPotential d μ y).toReal

theorem vacancyDatum_properties (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x,newtonianPotential d μ x≤1) :
    Measurable (vacancyDatum d μ) ∧ (∀ y,0≤vacancyDatum d μ y) ∧
      (∀ y,‖vacancyDatum d μ y‖≤1) := by
  have hm : Measurable (vacancyDatum d μ) :=
    measurable_const.sub (newtonianPotential_measurable d μ).ennreal_toReal
  have hbound (y : Ambient d) : 0≤vacancyDatum d μ y ∧ vacancyDatum d μ y≤1 := by
    have hreal : (newtonianPotential d μ y).toReal≤1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠∞) (hU y)
    exact ⟨sub_nonneg.mpr hreal,sub_le_self _ ENNReal.toReal_nonneg⟩
  refine ⟨hm,fun y => (hbound y).1,fun y => ?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (hbound y).1] using (hbound y).2

theorem vacancy_eq_realHeat (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) : vacancy d μ t=realHeat d t (vacancyDatum d μ) :=
  funext (fun x => (vacancy_eq_heat_convolution d hd μ hU ht x).2)

theorem vacancy_hasFDerivAt (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    Integrable (fun y => vacancyDatum d μ y • fderiv ℝ (kernel d t) (x-y)) ∧
      HasFDerivAt (vacancy d μ t)
        (∫ y,vacancyDatum d μ y • fderiv ℝ (kernel d t) (x-y)) x := by
  obtain ⟨hm,h0,h1⟩ := vacancyDatum_properties d μ hU
  rw [vacancy_eq_realHeat d hd μ hU ht]
  exact ⟨realHeat_derivative_integrable d ht hm zero_le_one h1 x,
    realHeat_hasFDerivAt d ht hm zero_le_one h1 x⟩

theorem vacancy_mark_translation_bound (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {ρ : ℝ} (hρ : 0<ρ) (y z : Ambient d) :
    vacancy d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤
      ((2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2))*vacancy d μ (2*ρ^2) y := by
  obtain ⟨hm,h0,h1⟩ := vacancyDatum_properties d μ hU
  rw [vacancy_eq_realHeat d hd μ hU (sq_pos_of_pos hρ),
    vacancy_eq_realHeat d hd μ hU (by positivity : 0<2*ρ^2)]
  exact realHeat_mark_translation_bound d hρ hm h0 h1 y z

theorem vacancy_gradient_mark_translation_bound (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {ρ : ℝ} (hρ : 0<ρ) (y z : Ambient d) :
    ‖gradient (vacancy d μ (ρ^2)) (y+(Real.sqrt 2*ρ) • z)‖≤
      (2*(2 : ℝ)^((d : ℝ)/2)*Real.exp (3*‖z‖^2/4)/ρ)*vacancy d μ (2*ρ^2) y := by
  obtain ⟨hm,h0,h1⟩ := vacancyDatum_properties d μ hU
  rw [vacancy_eq_realHeat d hd μ hU (sq_pos_of_pos hρ),
    vacancy_eq_realHeat d hd μ hU (by positivity : 0<2*ρ^2)]
  exact realHeat_gradient_mark_translation_bound d hρ hm h0 zero_le_one h1 y z

theorem vacancy_gradient_le_scale (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {ρ : ℝ} (hρ : 0<ρ) (y : Ambient d) :
    ‖gradient (vacancy d μ (ρ^2)) y‖≤2*(2 : ℝ)^((d : ℝ)/2)/ρ := by
  obtain ⟨hm,h0,h1⟩ := vacancyDatum_properties d μ hU
  rw [vacancy_eq_realHeat d hd μ hU (sq_pos_of_pos hρ)]
  simpa only [mul_one] using realHeat_gradient_le_scale d hρ hm h0 zero_le_one h1 y

theorem density_mark_translation_bound (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {ρ : ℝ} (hρ : 0<ρ) (y z : Ambient d) :
    density d μ (ρ^2) (y+(Real.sqrt 2*ρ) • z)≤
      ((2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2))*density d μ (2*ρ^2) y := by
  let C : ℝ := (2 : ℝ)^((d : ℝ)/2)*Real.exp (‖z‖^2/2)
  unfold density
  rw [←integral_const_mul]
  exact integral_mono
    (kernel_integrable_finite_measure d μ (sq_pos_of_pos hρ) (y+(Real.sqrt 2*ρ) • z))
    ((kernel_integrable_finite_measure d μ (by positivity : 0<2*ρ^2) y).const_mul C)
    (kernel_mark_translation_bound d hρ y z)

end HarmonicMeasure.Heat

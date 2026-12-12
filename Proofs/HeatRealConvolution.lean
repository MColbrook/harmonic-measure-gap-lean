module

public import HeatPositivity
public import HeatPotentialLimit

@[expose] public section


/-! The vacancy is exactly the manuscript's real Gaussian convolution of
1-U. Actual boundedness of U proves all the real integrability statements;
no default nonintegrable Bochner value enters the identities. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem newtonianPotential_measurable (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ] :
    Measurable (newtonianPotential d μ) := by
  have hm : Measurable (fun p : Ambient d × Ambient d => newtonianKernel d p.1 p.2) :=
    measurable_const.mul (rieszKernel_continuous (d-2)).measurable
  exact hm.lintegral_prod_right'

theorem kernel_reflected_integrable (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    Integrable (fun y => kernel d t (x-y)) :=
  (kernel_translated_integrable d ht x).congr
    (ae_of_all _ (fun y => kernel_sub_comm d t y x))

theorem kernel_reflected_integral (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    (∫ y,kernel d t (x-y))=1 := by
  calc
    _ = ∫ y,kernel d t (y-x) := integral_congr_ae (ae_of_all _ (kernel_sub_comm d t x))
    _ = 1 := kernel_translated_integral d ht x

theorem potential_heat_integrable (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (hU : ∀ x,newtonianPotential d μ x≤1) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    Integrable (fun y => kernel d t (x-y)*(newtonianPotential d μ y).toReal) := by
  have hm : AEStronglyMeasurable (fun y => (newtonianPotential d μ y).toReal) volume :=
    (newtonianPotential_measurable d μ).ennreal_toReal.aestronglyMeasurable
  apply (kernel_reflected_integrable d ht x).mul_bdd hm
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠∞) (hU y)

theorem regularizedPotential_toReal_eq_integral (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    (regularizedPotential d μ t x).toReal=
      ∫ y,kernel d t (x-y)*(newtonianPotential d μ y).toReal := by
  have hi := potential_heat_integrable d μ hU ht x
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (fun y => mul_nonneg (kernel_pos d ht (x-y)).le ENNReal.toReal_nonneg))
    hi.aestronglyMeasurable]
  congr 1
  rw [←heatOperator_newtonianPotential d hd μ ht x]
  apply lintegral_congr_ae
  exact ae_of_all _ fun y => by
    change ENNReal.ofReal (kernel d t (x-y))*newtonianPotential d μ y=
      ENNReal.ofReal (kernel d t (x-y)*(newtonianPotential d μ y).toReal)
    rw [ENNReal.ofReal_mul (kernel_pos d ht _).le,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) (hU y))]

theorem vacancy_eq_heat_convolution (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    Integrable (fun y => kernel d t (x-y)*(1-(newtonianPotential d μ y).toReal)) ∧
      vacancy d μ t x=∫ y,kernel d t (x-y)*(1-(newtonianPotential d μ y).toReal) := by
  have hk := kernel_reflected_integrable d ht x
  have hku := potential_heat_integrable d μ hU ht x
  have heq : (fun y => kernel d t (x-y)*(1-(newtonianPotential d μ y).toReal))=
      (fun y => kernel d t (x-y)-kernel d t (x-y)*(newtonianPotential d μ y).toReal) := by
    funext y;ring
  rw [heq]
  refine ⟨hk.sub hku,?_⟩
  rw [integral_sub hk hku,kernel_reflected_integral d ht x,
    ←regularizedPotential_toReal_eq_integral d hd μ hU ht x]
  rfl

theorem vacancy_tendsto_at_contact (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (x : Ambient d)
    (hcontact : newtonianPotential d μ x=1) :
    Tendsto (fun t : ℝ => vacancy d μ t x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hreal := (ENNReal.continuousAt_toReal (x := newtonianPotential d μ x)
    (by rw [hcontact];simp)).tendsto.comp (regularizedPotential_tendsto_zero d hd μ x)
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub hreal
  simpa only [vacancy,hcontact,ENNReal.toReal_one,sub_self,Function.comp_def] using hh

end HarmonicMeasure.Heat

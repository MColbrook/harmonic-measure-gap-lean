module

public import HeatFiniteSource
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-! Actual joint integrability, Fubini and exact mass preservation for the
Gaussian source regularization. These hold for every genuine finite measure;
no compactness or pre-assumed Fubini interchange is needed. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology
namespace HarmonicMeasure.Heat

theorem kernel_translated_integrable (d : ℕ) {t : ℝ} (ht : 0<t) (y : Ambient d) :
    Integrable (fun x => kernel d t (x-y)) := by
  apply ((measurePreserving_add_right (volume : Measure (Ambient d)) y).integrable_comp_emb
    (Homeomorph.addRight y).measurableEmbedding).mp
  simpa only [Function.comp_def,add_sub_cancel_right] using kernel_integrable d ht

theorem kernel_translated_integral (d : ℕ) {t : ℝ} (ht : 0<t) (y : Ambient d) :
    (∫ x,kernel d t (x-y))=1 := by
  have hh := integral_add_right_eq_self (μ := (volume : Measure (Ambient d)))
    (fun x => kernel d t (x-y)) y
  simpa only [add_sub_cancel_right,kernel_integral d ht] using hh.symm

theorem kernel_integrable_finite_measure (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) (x : Ambient d) : Integrable (fun y => kernel d t (x-y)) μ := by
  apply (integrable_const ((4*Real.pi*t)^(-(d : ℝ)/2))).mono'
    ((kernel_contDiff d t).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  exact ae_of_all _ fun y => by
    change ‖kernel d t (x-y)‖≤(4*Real.pi*t)^(-(d : ℝ)/2)
    rw [Real.norm_eq_abs,abs_of_pos (kernel_pos d ht (x-y))]
    exact kernel_le_prefactor d ht (x-y)

theorem kernel_joint_integrable (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) :
    Integrable (fun p : Ambient d × Ambient d => kernel d t (p.2-p.1)) (μ.prod volume) := by
  have hc : Continuous (fun p : Ambient d × Ambient d => kernel d t (p.2-p.1)) :=
    (kernel_contDiff d t).continuous.comp (continuous_snd.sub continuous_fst)
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (kernel_translated_integrable d ht),?_⟩
  have heq (y : Ambient d) : (∫ x,‖kernel d t (x-y)‖)=1 := by
    calc
      _ = ∫ x,kernel d t (x-y) := integral_congr_ae (ae_of_all _ fun x =>
        Real.norm_of_nonneg (kernel_pos d ht (x-y)).le)
      _ = 1 := kernel_translated_integral d ht y
  simpa only [heq] using (integrable_const (1 : ℝ) (μ := μ))

theorem density_integrable (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) : Integrable (density d μ t) :=
  (kernel_joint_integrable d μ ht).integral_prod_right

theorem density_integral_mass (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) : (∫ x,density d μ t x)=(μ univ).toReal := by
  unfold density
  rw [←integral_integral_swap (kernel_joint_integrable d μ ht)]
  simp_rw [kernel_translated_integral d ht]
  simp [measureReal_def]

end HarmonicMeasure.Heat

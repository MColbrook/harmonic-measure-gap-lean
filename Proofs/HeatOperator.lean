module

public import HeatPotential
public import HeatSemigroup
public import Mathlib.MeasureTheory.Group.LIntegral

@[expose] public section


/-! The literal heat convolution of a positive extended potential is its
positive-time heat tail. All interchanges below are Tonelli interchanges of
the actual kernels. Infinity is retained until a separate bound proves finiteness. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

def heatOperator (d : ℕ) (t : ℝ) (F : Ambient d → ℝ≥0∞) (x : Ambient d) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (kernel d t (x-y))*F y

theorem kernel_sub_comm (d : ℕ) (t : ℝ) (x y : Ambient d) :
    kernel d t (x-y)=kernel d t (y-x) := by
  unfold kernel
  rw [norm_sub_rev]

theorem kernel_lintegral (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    (∫⁻ y,ENNReal.ofReal (kernel d t (x-y)))=1 := by
  have heq : (fun y => ENNReal.ofReal (kernel d t (x-y)))=
      (fun y => ENNReal.ofReal (kernel d t (y-x))) :=
    funext (fun y => congrArg ENNReal.ofReal (kernel_sub_comm d t x y))
  rw [heq]
  rw [←ofReal_integral_eq_lintegral_ofReal (kernel_translated_integrable d ht x)
    (ae_of_all _ (fun y => (kernel_pos d ht (y-x)).le)),kernel_translated_integral d ht x]
  norm_num

theorem heatOperator_one (d : ℕ) {t : ℝ} (ht : 0<t) (x : Ambient d) :
    heatOperator d t (fun _ => 1) x=1 := by
  simpa only [heatOperator,mul_one] using kernel_lintegral d ht x

theorem heatOperator_mono (d : ℕ) (t : ℝ) {F G : Ambient d → ℝ≥0∞}
    (hFG : ∀ y,F y≤G y) (x : Ambient d) :
    heatOperator d t F x≤heatOperator d t G x :=
  lintegral_mono (fun y => mul_le_mul' le_rfl (hFG y))

theorem ofReal_density (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    ENNReal.ofReal (density d μ t x)=∫⁻ y,ENNReal.ofReal (kernel d t (x-y)) ∂μ :=
  ofReal_integral_eq_lintegral_ofReal (kernel_integrable_finite_measure d μ ht x)
    (ae_of_all _ (fun y => (kernel_pos d ht (x-y)).le))

theorem density_joint_measurable (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ] :
    Measurable (fun p : ℝ × Ambient d => density d μ p.1 p.2) := by
  have hm : Measurable (fun p : (ℝ × Ambient d) × Ambient d =>
      kernel d p.1.1 (p.1.2-p.2)) := by unfold kernel;fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem kernel_lintegral_semigroup_shifted (d : ℕ) {t s : ℝ}
    (ht : 0<t) (hs : 0<s) (x z : Ambient d) :
    (∫⁻ y,ENNReal.ofReal (kernel d t (x-y))*ENNReal.ofReal (kernel d s (y-z)))=
      ENNReal.ofReal (kernel d (t+s) (x-z)) := by
  have hc := kernel_semigroup d ht hs (x-z)
  have he := ofReal_integral_eq_lintegral_ofReal hc.1
    (ae_of_all _ (fun y => mul_nonneg (kernel_pos d ht ((x-z)-y)).le (kernel_pos d hs y).le))
  rw [hc.2] at he
  have hh := lintegral_add_right_eq_self (μ := (volume : Measure (Ambient d)))
    (fun y => ENNReal.ofReal (kernel d t (x-y))*ENNReal.ofReal (kernel d s (y-z))) z
  have hsub (y : Ambient d) : x-(y+z)=(x-z)-y := by abel
  simp only [hsub,add_sub_cancel_right] at hh
  rw [←hh]
  simpa only [ENNReal.ofReal_mul (kernel_pos d ht _).le] using he.symm

theorem heatOperator_density (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {t s : ℝ} (ht : 0<t) (hs : 0<s) (x : Ambient d) :
    heatOperator d t (fun y => ENNReal.ofReal (density d μ s y)) x=
      ENNReal.ofReal (density d μ (t+s) x) := by
  have hm : Measurable (fun p : Ambient d × Ambient d =>
      ENNReal.ofReal (kernel d t (x-p.1))*ENNReal.ofReal (kernel d s (p.1-p.2))) := by
    unfold kernel;fun_prop
  unfold heatOperator
  simp_rw [ofReal_density d μ hs]
  calc
    _ = ∫⁻ y,∫⁻ z,ENNReal.ofReal (kernel d t (x-y))*
        ENNReal.ofReal (kernel d s (y-z)) ∂μ := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ z,(∫⁻ y,ENNReal.ofReal (kernel d t (x-y))*
        ENNReal.ofReal (kernel d s (y-z))) ∂μ := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ z,ENNReal.ofReal (kernel d (t+s) (x-z)) ∂μ := by
      apply lintegral_congr_ae
      exact ae_of_all _ (kernel_lintegral_semigroup_shifted d ht hs x)
    _ = _ := (ofReal_density d μ (add_pos ht hs) x).symm

theorem heatOperator_newtonianPotential (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0<t) (x : Ambient d) :
    heatOperator d t (newtonianPotential d μ) x=regularizedPotential d μ t x := by
  have hm : Measurable (fun p : Ambient d × ℝ =>
      ENNReal.ofReal (kernel d t (x-p.1))*ENNReal.ofReal (density d μ p.2 p.1)) := by
    have hleft : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (kernel d t (x-p.1))) := by
      unfold kernel;fun_prop
    have hright : Measurable (fun p : Ambient d × ℝ => ENNReal.ofReal (density d μ p.2 p.1)) :=
      ((density_joint_measurable d μ).comp (measurable_snd.prodMk measurable_fst)).ennreal_ofReal
    exact hleft.mul hright
  unfold heatOperator
  simp_rw [newtonianPotential_eq_lintegral_heat d hd μ]
  calc
    _ = ∫⁻ y,∫⁻ s in Ioi (0 : ℝ),ENNReal.ofReal (kernel d t (x-y))*
        ENNReal.ofReal (density d μ s y) := by
      apply lintegral_congr_ae
      exact ae_of_all _ fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ s in Ioi (0 : ℝ),∫⁻ y,ENNReal.ofReal (kernel d t (x-y))*
        ENNReal.ofReal (density d μ s y) := lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ s in Ioi (0 : ℝ),ENNReal.ofReal (density d μ (t+s) x) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact heatOperator_density d μ ht hs x
    _ = regularizedPotential d μ t x := by
      let F : ℝ → ℝ≥0∞ := fun b => ENNReal.ofReal (density d μ b x)
      have hh := lintegral_add_right_eq_self (μ := (volume : Measure ℝ)) ((Ioi t).indicator F) t
      have heq : (fun s => (Ioi t).indicator F (s+t))=
          (Ioi (0 : ℝ)).indicator (fun s => F (t+s)) := by
        funext s
        by_cases hs : 0<s
        · simp [Set.indicator_of_mem,mem_Ioi,hs,show t<s+t by linarith,add_comm s t]
        · simp [Set.indicator_of_notMem,mem_Ioi,hs,show ¬t<s+t by linarith]
      rw [heq,lintegral_indicator measurableSet_Ioi,lintegral_indicator measurableSet_Ioi] at hh
      exact hh

theorem regularizedPotential_le_one (d : ℕ) (hd : 3≤d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ] (hU : ∀ x,newtonianPotential d μ x≤1)
    {t : ℝ} (ht : 0<t) (x : Ambient d) : regularizedPotential d μ t x≤1 := by
  rw [←heatOperator_newtonianPotential d hd μ ht x,←heatOperator_one d ht x]
  exact heatOperator_mono d t hU x

end HarmonicMeasure.Heat

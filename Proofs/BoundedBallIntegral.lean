module

public import HarmonicMeasure.Reduction.CurvatureRegularity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section


/-! Passing a uniform local integral bound through genuine Euclidean ball
exhaustion. The local integrability is derived from measurability and the
pointwise [0,1] bound, and global integrability is a conclusion. -/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Analytic

theorem bounded_measurable_integrableOn_closedBall (d : ℕ) (e : Ambient d → ℝ)
    (he : Measurable e) (hen : ∀ x,0≤e x) (heb : ∀ x,e x≤1) (R : ℝ) :
    IntegrableOn e (closedBall 0 R) := by
  letI : IsFiniteMeasure (volume.restrict (closedBall (0 : Ambient d) R)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (isCompact_closedBall (0 : Ambient d) R).measure_lt_top⟩
  apply (integrable_const (1 : ℝ)).mono' he.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (hen x)]
  exact heb x

theorem integrable_of_uniform_closedBall_integral (d : ℕ) (e : Ambient d → ℝ)
    (he : Measurable e) (hen : ∀ x,0≤e x) (heb : ∀ x,e x≤1)
    (C : ℝ) (hC : 0≤C)
    (hball : ∀ n : ℕ,(∫ x in closedBall (0 : Ambient d) (n : ℝ),e x)≤C) :
    Integrable e ∧ (∫ x,e x)≤C := by
  have hEn (n : ℕ) : (∫⁻ x in closedBall (0 : Ambient d) (n : ℝ),ENNReal.ofReal (e x))≤ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (bounded_measurable_integrableOn_closedBall d e he hen heb (n : ℝ)) (ae_of_all _ hen)]
    exact ENNReal.ofReal_le_ofReal (hball n)
  have hd : Directed (· ⊆ ·) (fun n : ℕ => closedBall (0 : Ambient d) (n : ℝ)) := by
    intro i j
    refine ⟨max i j,closedBall_subset_closedBall ?_,closedBall_subset_closedBall ?_⟩
    · exact_mod_cast le_max_left i j
    · exact_mod_cast le_max_right i j
  have hex := setLIntegral_iUnion_of_directed (μ := (volume : Measure (Ambient d)))
    (fun x => ENNReal.ofReal (e x)) hd
  rw [iUnion_closedBall_nat,Measure.restrict_univ] at hex
  have hglobal : (∫⁻ x,ENNReal.ofReal (e x))≤ENNReal.ofReal C := by
    rw [hex]
    exact iSup_le hEn
  have hfinite : (∫⁻ x,ENNReal.ofReal (e x))≠∞ :=
    ne_of_lt (hglobal.trans_lt ENNReal.ofReal_lt_top)
  have hi : Integrable e := (lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable
    (ae_of_all _ hen)).mp hfinite
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hen)] at hglobal
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hglobal

end HarmonicMeasure.Analytic

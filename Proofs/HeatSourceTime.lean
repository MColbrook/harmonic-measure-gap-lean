module

public import HeatTailSemigroup
public import CompactDerivIntegral
public import HeatKernelCalculus

@[expose] public section


/-! Actual finite-compact-source time continuity and tail derivative. The
positive-time exponential chart makes the Gaussian genuinely smooth on the
whole parameter line, so the existing compact-source differentiation theorem
applies without any assumption at time zero. Ordinary FTC then differentiates
the actual tail decomposition. Atomic sources are allowed. -/

noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff

namespace HarmonicMeasure.Heat

theorem kernel_exp_time_joint_contDiff (d : ℕ) (x : Ambient d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Ambient d => kernel d (Real.exp p.1) (x - p.2)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hg : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : ℝ × Ambient d => (Real.exp q.1, x - q.2)) :=
    contDiff_fst.exp.prodMk (contDiff_const.sub contDiff_snd)
  exact (kernel_joint_contDiffAt d (Real.exp p.1, x - p.2) (Real.exp_pos _)).comp p hg.contDiffAt

theorem density_continuousAt_time (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) (x : Ambient d) :
    ContinuousAt (fun s : ℝ => density d μ s x) τ := by
  have hchart : ContDiff ℝ (⊤ : ℕ∞)
      (fun r : ℝ => ∫ y, kernel d (Real.exp r) (x - y) ∂μ) :=
    contDiff_infty_integral_of_compact_carried μ K hK hμ (kernel_exp_time_joint_contDiff d x)
  have hc := hchart.continuous.continuousAt.comp (Real.continuousAt_log hτ.ne')
  apply hc.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hτ] with r hr
  simp only [Function.comp_def, Real.exp_log hr, density]

theorem regularizedPotential_hasDerivAt_time (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) (x : Ambient d) :
    HasDerivAt (fun s : ℝ => (regularizedPotential d μ s x).toReal)
      (-density d μ τ x) τ := by
  let a := τ / 2
  have ha : 0 < a := half_pos hτ
  have haτ : a < τ := half_lt_self hτ
  have hi := regularizedPotential_toReal_sub_eq_integral d hd μ K hK hμ ha haτ.le x
  have hm : Measurable (fun s : ℝ => density d μ s x) :=
    (density_joint_measurable d μ).comp (measurable_id.prodMk measurable_const)
  have hprim := intervalIntegral.integral_hasDerivAt_right hi.1
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (density_continuousAt_time d μ K hK hμ hτ x)
  have hdif := (hasDerivAt_const τ (regularizedPotential d μ a x).toReal).sub hprim
  have hder : HasDerivAt (fun s : ℝ => (regularizedPotential d μ a x).toReal -
      ∫ b in a..s, density d μ b x) (-density d μ τ x) τ := by
    convert! hdif using 1
    simp only [zero_sub]
  apply hder.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds haτ] with s hs
  have hrel := (regularizedPotential_toReal_sub_eq_integral d hd μ K hK hμ ha hs.le x).2
  linarith


end HarmonicMeasure.Heat

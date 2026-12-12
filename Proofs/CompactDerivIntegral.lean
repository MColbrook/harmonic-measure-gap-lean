module

public import HarmonicMeasure.CompactSmoothIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section


/-! Real-parameter differentiation against an actual finite compact carrier.
The existing genuine compact integral theorem supplies all derivative bounds
and integrability. The exponential chart handles the open positive-time axis
without introducing a global smoothness assertion across time zero. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential

theorem hasDerivAt_integral_of_compact_carried
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (K : Set Y) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {F : ℝ × Y → ℝ} (hF : ContDiff ℝ 1 F) (x : ℝ) (D : Y → ℝ)
    (hD : ∀ y, HasDerivAt (fun s => F (s, y)) (D y) x) :
    Integrable D μ ∧ HasDerivAt (fun s => ∫ y, F (s, y) ∂μ) (∫ y, D y ∂μ) x := by
  have hP : Continuous (fun y => firstPartial F (x, y)) :=
    ((hF.continuous_fderiv (by simp)).clm_comp continuous_const).comp
      (continuous_const.prodMk continuous_id)
  have hEval (y : Y) : firstPartial F (x, y) (1 : ℝ) = D y := by
    have hin : HasFDerivAt (fun s : ℝ => (s, y)) (ContinuousLinearMap.inl ℝ ℝ Y) x := by
      convert! (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x) using 1
    have hf : HasFDerivAt (fun s => F (s, y)) (firstPartial F (x, y)) x :=
      (hF.differentiable_one (x, y)).hasFDerivAt.comp x hin
    have he := hf.unique (hD y).hasFDerivAt
    simpa using congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  have hPeq : (fun y => firstPartial F (x, y) (1 : ℝ)) = D := funext hEval
  have hDc : Continuous D := hPeq ▸ hP.clm_apply continuous_const
  have hPi : Integrable (fun y => firstPartial F (x, y)) μ :=
    integrable_continuous_of_compact_carried μ K hK hμ hP
  refine ⟨integrable_continuous_of_compact_carried μ K hK hμ hDc, ?_⟩
  have hi := (hasFDerivAt_integral_of_compact_carried μ K hK hμ hF x).hasDerivAt
  apply hi.congr_deriv
  rw [ContinuousLinearMap.integral_apply hPi]
  exact integral_congr_ae (ae_of_all _ hEval)

theorem hasDerivAt_of_exp_chart {f : ℝ → ℝ} {a t : ℝ} (ht : 0 < t)
    (h : HasDerivAt (fun s => f (Real.exp s)) (t * a) (Real.log t)) :
    HasDerivAt f a t := by
  have hc := h.comp t (Real.hasDerivAt_log ht.ne')
  have hd : (t * a) * t⁻¹ = a := by field_simp
  have hh : HasDerivAt (fun s => f (Real.exp (Real.log s))) a t := by
    simpa only [Function.comp_def, hd] using hc
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  rw [Real.exp_log hs]


end HarmonicMeasure.Potential

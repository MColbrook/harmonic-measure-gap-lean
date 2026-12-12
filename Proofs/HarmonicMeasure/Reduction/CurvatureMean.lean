module

public import HarmonicMeasure.Reduction.CurvatureRegularity
public import HarmonicMeasure.Reduction.WeightedScale

@[expose] public section


noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace HarmonicMeasure.Reduction

theorem cutoff_normalSecond_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    (hψ0 : ∀ x, 0 ≤ ψ x) :
    Integrable (fun x => ψ x * normalSecond (rawHessian v x) (gradient v x)) volume := by
  apply (cutoff_hessianControl_integrable d v ψ hv hψ hsupp).mono'
    (hψ.measurable.mul (smooth_normalSecond_measurable d v hv)).aestronglyMeasurable
  filter_upwards [] with x
  change |ψ x * normalSecond (rawHessian v x) (gradient v x)| ≤ ψ x * ‖rawHessian v x‖
  rw [abs_mul, abs_of_nonneg (hψ0 x)]
  exact mul_le_mul_of_nonneg_left (normalSecond_abs_le _ _) (hψ0 x)

theorem cutoff_trace_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) :
    Integrable (fun x => ψ x * hessianTrace v x) volume :=
  (hψ.mul (smooth_hessianTrace_continuous d v hv)).integrable_of_hasCompactSupport
    hsupp.mul_right

theorem cutoff_weighted_curvature_integrable (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x) :
    Integrable (fun x => (ψ x * energyWeight v x) * curvature v x) volume := by
  have hm := (hψ.mul (smooth_energyWeight_continuous d v hv hpos)).measurable.mul
    (smooth_curvature_measurable d v hv hpos)
  apply (integrable_norm_iff hm.aestronglyMeasurable).mp
  change Integrable (fun x => ‖(ψ x * energyWeight v x) * curvature v x‖) volume
  have heq : (fun x => ‖(ψ x * energyWeight v x) * curvature v x‖) =
      (fun x => (ψ x * energyWeight v x) * |curvature v x|) := by
    funext x
    have hw : 0 ≤ ψ x * energyWeight v x :=
      mul_nonneg (hψ0 x) (pointWeight_nonnegative (v x) (gradient v x) (hpos x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
  rw [heq]
  exact cutoff_weighted_curvature_abs_integrable d v ψ hv hpos hψ hsupp hψ0

theorem raw_curvature_mean_comparison (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hf : ∀ x, 0 ≤ hessianTrace v x) :
    (∫ x, ψ x * normalSecond (rawHessian v x) (gradient v x)) -
      (∫ x, ψ x * hessianTrace v x) ≤
        ∫ x, (ψ x * energyWeight v x) * curvature v x := by
  have hN := cutoff_normalSecond_integrable d v ψ hv hψ hsupp hψ0
  have hT := cutoff_trace_integrable d v ψ hv hψ hsupp
  have hC := cutoff_weighted_curvature_integrable d v ψ hv hpos hψ hsupp hψ0
  rw [← integral_sub hN hT]
  apply integral_mono (hN.sub hT) hC
  intro x
  have hp := weightedCurvature_ge_normalSecond_sub_trace
    (v x) (gradient v x) (rawHessian v x) (hpos x) (hf x)
  have hmul := mul_le_mul_of_nonneg_left hp (hψ0 x)
  change ψ x * normalSecond (rawHessian v x) (gradient v x) -
      ψ x * hessianTrace v x ≤ (ψ x * energyWeight v x) * curvature v x
  convert hmul using 1 <;> dsimp only [hessianTrace, energyWeight, curvature] <;> ring

theorem actual_curvature_law_mean_comparison (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hf : ∀ x, 0 ≤ hessianTrace v x)
    (hZ : 0 < totalWeight volume (fun x => ψ x * energyWeight v x)) :
    (∫ x, ψ x * normalSecond (rawHessian v x) (gradient v x)) -
      (∫ x, ψ x * hessianTrace v x) ≤
        totalWeight volume (fun x => ψ x * energyWeight v x) *
          (∫ h : ℝ, h ∂weightedLaw volume (fun x => ψ x * energyWeight v x) (curvature v)) := by
  rw [scaled_integral_weightedLaw volume (fun x => ψ x * energyWeight v x) (curvature v)
    (fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x)))
    (hψ.mul (smooth_energyWeight_continuous d v hv hpos)).measurable hZ
    (smooth_curvature_measurable d v hv hpos) (fun h : ℝ => h) measurable_id]
  exact raw_curvature_mean_comparison d v ψ hv hpos hψ hsupp hψ0 hf

theorem cutoff_trace_mass_range (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ)
    (hψrange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) (hf : ∀ x, 0 ≤ hessianTrace v x)
    (hfi : Integrable (hessianTrace v) volume) (hfmass : (∫ x, hessianTrace v x) = 1) :
    0 ≤ (∫ x, ψ x * hessianTrace v x) ∧ (∫ x, ψ x * hessianTrace v x) ≤ 1 := by
  constructor
  · exact integral_nonneg (fun x => mul_nonneg (hψrange x).1 (hf x))
  · calc
      (∫ x, ψ x * hessianTrace v x) ≤ ∫ x, hessianTrace v x := by
        apply integral_mono (cutoff_trace_integrable d v ψ hv hψ hsupp) hfi
        intro x
        have h := mul_le_mul_of_nonneg_right (hψrange x).2 (hf x)
        simpa only [one_mul] using h
      _ = 1 := hfmass

end HarmonicMeasure.Reduction


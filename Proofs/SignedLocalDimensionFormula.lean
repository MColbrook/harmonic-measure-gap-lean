module

public import LocalDimensionFormula
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! The manuscript's literal signed extended-real liminf formula. Finite
measure and almost-everywhere positive ball masses prove the lower liminf
is nonnegative; the ENNReal truncation used for growth therefore preserves
the entire intended local dimension. The signed essSup identity requires
the source measure to be nonzero, as its EReal bottom is minus infinity. -/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.Heat
open scoped Topology ENNReal NNReal
namespace HarmonicMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

def signedLowerLocalDimension (μ : Measure X) (x : X) : EReal :=
  liminf (fun r : ℝ => (localLogRatio μ x r : EReal)) (𝓝[>] (0 : ℝ))

theorem lowerLocalDimension_eq_signed_toENNReal (μ : Measure X) (x : X) :
    lowerLocalDimension μ x=(signedLowerLocalDimension μ x).toENNReal := by
  have hMono : Monotone EReal.toENNReal := fun _ _ h => EReal.toENNReal_le_toENNReal h
  have h := hMono.map_liminf_of_continuousAt (F := 𝓝[>] (0 : ℝ))
    (fun r : ℝ => (localLogRatio μ x r : EReal)) EReal.continuous_toENNReal.continuousAt
  simpa only [lowerLocalDimension,signedLowerLocalDimension,Function.comp_def,EReal.real_coe_toENNReal] using h.symm

theorem localLogRatio_eventually_ge_neg_eps (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (hPos : ∀ r : ℝ,0<r → 0<μ (ball x r)) :
    ∀ ε : ℝ,0<ε → ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),-ε≤localLogRatio μ x r := by
  let M : ℝ := (μ univ).toReal
  have hMass : 0<μ univ := (hPos 1 (by norm_num)).trans_le (measure_mono (subset_univ _))
  have hM : 0<M := ENNReal.toReal_pos hMass.ne' (measure_ne_top μ univ)
  have hBound : ∀ r : ℝ,0<r → 0<(μ (ball x r)).toReal ∧ (μ (ball x r)).toReal≤M*r^(0 : ℝ) := by
    intro r hr
    refine ⟨ENNReal.toReal_pos (hPos r hr).ne' (measure_ne_top μ _),?_⟩
    simpa only [Real.rpow_zero,mul_one] using
      ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ (ball x r)))
  have h := eventually_negativeLog_lower_of_power_bound (fun r : ℝ => (μ (ball x r)).toReal) hM hBound
  intro ε hε
  filter_upwards [h ε hε] with r hr
  have hEq : (-Real.log (μ (ball x r)).toReal)/logScale r=localLogRatio μ x r := by
    rw [logScale_eq_neg_log,neg_div_neg_eq]
    rfl
  simpa only [zero_sub,hEq] using hr

theorem signedLowerLocalDimension_nonneg (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (hPos : ∀ r : ℝ,0<r → 0<μ (ball x r)) :
    0≤signedLowerLocalDimension μ x := by
  have hEach (ε : ℝ) (hε : 0<ε) : ((-ε : ℝ) : EReal)≤signedLowerLocalDimension μ x := by
    apply le_liminf_of_le (by isBoundedDefault)
    exact (localLogRatio_eventually_ge_neg_eps μ x hPos ε hε).mono fun r hr => EReal.coe_le_coe_iff.mpr hr
  have hReal : Tendsto (fun ε : ℝ => -ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) from
      tendsto_id'.mpr nhdsWithin_le_nhds).neg
  have hZero : Tendsto (fun ε : ℝ => ((-ε : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr hReal
  apply le_of_tendsto hZero
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hEach ε hε

theorem signedLowerLocalDimension_eq_coe_lowerLocalDimension
    (μ : Measure X) [IsFiniteMeasure μ] (x : X)
    (hPos : ∀ r : ℝ,0<r → 0<μ (ball x r)) :
    signedLowerLocalDimension μ x=(lowerLocalDimension μ x : EReal) := by
  have h := EReal.coe_toENNReal (signedLowerLocalDimension_nonneg μ x hPos)
  rw [←lowerLocalDimension_eq_signed_toENNReal] at h
  exact h.symm

theorem upperHausdorffDim_eq_essSup_signed_liminf
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ≠0) :
    (upperHausdorffDim μ : EReal)=
      essSup (fun x => liminf (fun r : ℝ =>
        ((Real.log ((μ (ball x r)).toReal)/Real.log r : ℝ) : EReal)) (𝓝[>] (0 : ℝ))) μ := by
  letI : NeZero μ := ⟨hμ⟩
  have hAE : signedLowerLocalDimension μ=ᵐ[μ] fun x => (lowerLocalDimension μ x : EReal) :=
    (ae_ball_mass_positive μ).mono fun x hx => signedLowerLocalDimension_eq_coe_lowerLocalDimension μ x hx
  change (upperHausdorffDim μ : EReal)=essSup (signedLowerLocalDimension μ) μ
  rw [essSup_congr_ae hAE,upperHausdorffDim_eq_essSup_lowerLocalDimension]
  have hMap := EReal.coe_ennreal_strictMono.monotone.map_limsup_of_continuousAt
    (F := ae μ) (lowerLocalDimension μ) continuous_coe_ennreal_ereal.continuousAt
  simpa only [essSup,Function.comp_def] using hMap

end HarmonicMeasure

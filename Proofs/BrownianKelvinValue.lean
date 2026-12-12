module

public import BrownianKelvinOrigin

@[expose] public section


/-! Exact origin value for the actual smooth extension of the Kelvin landing
function. The assigned point value of the raw singular formula is not confused
with the removable extension. -/

set_option autoImplicit false
noncomputable section
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric
open scoped Laplacian

theorem exists_kelvin_hitting_extension_with_origin_value
    (d : ℕ) (hd : 3 ≤ d) (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K ⊆ closedBall (0 : Ambient d) (1 / 2))
    (A : Set (Ambient d)) (hA : MeasurableSet A) :
    ∃ v : Ambient d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 (1 / 2 : ℝ)) ∧
      (∀ x ∈ ball 0 (1 / 2 : ℝ), Δ v x = 0) ∧
      EqOn v (kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A))
        (ball 0 (1 / 2 : ℝ) \ {0}) ∧
      v 0 = (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨B, _hB, hError⟩ := exists_uniform_kelvin_origin_error d hd
  obtain ⟨C, _hC, hExtend⟩ := exists_uniform_kelvin_hitting_first_order_bound d hd
  obtain ⟨v, hv, hΔv, heq, _⟩ := hExtend K hK hHalf A hA
  refine ⟨v, hv, hΔv, heq, ?_⟩
  let U := ball (0 : Ambient d) (1 / 4 : ℝ)
  let M := (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A
  let T := B * M
  have hne : ∀ᵐ x : Ambient d ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using! (measure_singleton (0 : Ambient d))
  have hAE : ∀ᵐ x ∂volume.restrict U, |v x - M| ≤ T * ‖x‖ := by
    filter_upwards [ae_restrict_of_ae hne,
      ae_restrict_mem (isOpen_ball : IsOpen U).measurableSet] with x hx0 hx
    have hxhalf : x ∈ ball (0 : Ambient d) (1 / 2 : ℝ) :=
      ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hx
    have hpoint := hError K hK hHalf A hA x hx0 (mem_ball_zero_iff.mp hx)
    calc
      |v x - M| = |kelvinTransform d (hittingProbability d Kᶜ hK.isClosed.isOpen_compl A) x - M| := by rw [heq ⟨hxhalf, hx0⟩]
      _ ≤ B * (newtonianCoefficient d).toReal * (canonicalCapacitaryMeasure d hd K hK).real A * ‖x‖ := hpoint
      _ = T * ‖x‖ := by dsimp [T, M]; ring
  have hAbs : ContinuousOn (fun x => |v x - M|) U :=
    ((hv.continuousOn.mono (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2))).sub continuousOn_const).norm
  have hMaj : ContinuousOn (fun x : Ambient d => T * ‖x‖) U :=
    (continuous_const.mul continuous_norm).continuousOn
  have hAEmin : (fun x => min |v x - M| (T * ‖x‖)) =ᵐ[volume.restrict U] (fun x => |v x - M|) :=
    hAE.mono (fun _ hx => min_eq_left hx)
  have hMin := Measure.eqOn_open_of_ae_eq hAEmin (isOpen_ball : IsOpen U) (hAbs.inf hMaj) hAbs
  have hzero := min_eq_left_iff.mp (hMin (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4)))
  simp only [norm_zero, mul_zero] at hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

end HarmonicMeasure.Heat

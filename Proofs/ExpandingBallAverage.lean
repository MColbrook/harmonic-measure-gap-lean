module

public import LargeSetAverage
public import HarmonicMeanValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section


/-!
# Actual expanding-ball averages

The volume growth is proved from the exact native round-ball volume formula.
The global Lp average-decay theorem is applied to those genuine balls, and
the exact volume-preserving Hilbert dictionary transports an actual Euclidean
Lp function. No ball-average decay is assumed as a property of the source.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

theorem native_volume_ball_nat_tendsto_atTop (d : ℕ) (hd : 0 < d) (a : PDE.Vec d) :
    Tendsto (fun n : ℕ => (volume (PDE.euclideanBall a ((n : ℝ) + 1))).toReal)
      atTop atTop := by
  let c : ℝ := (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal
  have hc : 0 < c := PDE.volume_euclideanBall_toReal_pos 0 (by norm_num)
  apply tendsto_atTop.mpr
  intro b
  have hN : ∀ᶠ n : ℕ in atTop, b / c ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (b / c))
  filter_upwards [hN] with n hn
  rw [PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos a (by positivity)]
  change b ≤ ((n : ℝ) + 1) ^ d * c
  have hbase : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ hbase (show 1 ≤ d from hd)
  have hb : b ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp hn
  exact hb.trans (mul_le_mul_of_nonneg_right
    ((by linarith : (n : ℝ) ≤ (n : ℝ) + 1).trans hpow) hc.le)

theorem native_average_norm_nat_tendsto_zero_of_memLp
    (d : ℕ) (hd : 0 < d) {p : ℝ} (hp : 1 < p) {u : PDE.Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (a : PDE.Vec d) :
    Tendsto (fun n : ℕ => PDE.integralAverage
      (PDE.euclideanBall a ((n : ℝ) + 1)) (fun y => ‖u y‖)) atTop (𝓝 0) := by
  exact tendsto_average_norm_zero_of_memLp volume hp hu
    (fun n : ℕ => PDE.euclideanBall a ((n : ℝ) + 1))
    (fun _ => PDE.volume_euclideanBall_pos a (by positivity))
    (fun _ => PDE.volume_euclideanBall_ne_top a (by positivity))
    (native_volume_ball_nat_tendsto_atTop d hd a)

theorem native_average_norm_pullback_nat_tendsto_zero_of_memLp
    (d : ℕ) (hd : 0 < d) {p : ℝ} (hp : 1 < p) {u : PDE.HilbertVec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (a : PDE.Vec d) :
    Tendsto (fun n : ℕ => PDE.integralAverage
      (PDE.euclideanBall a ((n : ℝ) + 1)) (fun y => ‖u (PDE.Internal.toHilbert y)‖))
      atTop (𝓝 0) :=
  native_average_norm_nat_tendsto_zero_of_memLp d hd hp
    (hu.comp_measurePreserving PDE.Internal.measurePreserving_toHilbert) a

theorem native_average_norm_double_nat_tendsto_zero_of_memLp
    (d : ℕ) (hd : 0 < d) {p : ℝ} (hp : 1 < p) {u : PDE.Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) (a : PDE.Vec d) :
    Tendsto (fun n : ℕ => PDE.integralAverage
      (PDE.euclideanBall a (2 * ((n : ℝ) + 1))) (fun y => ‖u y‖)) atTop (𝓝 0) := by
  have hindex : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have h := (native_average_norm_nat_tendsto_zero_of_memLp d hd hp hu a).comp hindex
  have he (n : ℕ) : (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
    push_cast
    ring
  change Tendsto (fun n : ℕ => PDE.integralAverage
    (PDE.euclideanBall a (((2 * n + 1 : ℕ) : ℝ) + 1)) (fun y => ‖u y‖))
      atTop (𝓝 0) at h
  simpa only [he] using h

end HarmonicMeasure.Potential


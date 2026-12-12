module

public import Mathlib.Tactic
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section


/-! Final deterministic lower-limit passage for selected approximations.
Actual selected dimensions satisfy the proved lower bound; target source
exponents converge and their allowed errors vanish. The real liminf uses an
explicit eventual finite upper bound, as provided by the ambient dimension.
The extended nonnegative-real liminf requires no upper-bound assumption. -/
noncomputable section
open Filter
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem selected_dimension_lower_envelope
    (exponent error dimension : ℕ → ℝ) (target : ℝ)
    (hExponent : Tendsto exponent atTop (𝓝 target))
    (hError : Tendsto error atTop (𝓝 0))
    (hLower : ∀ᶠ j in atTop, exponent j-error j ≤ dimension j) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, target-δ ≤ dimension j := by
  have hSub := hExponent.sub hError
  simp only [sub_zero] at hSub
  intro δ hδ
  have hNear := (tendsto_order.mp hSub).1 (target-δ) (by linarith)
  filter_upwards [hNear, hLower] with j hj hLj
  change target-δ < exponent j-error j at hj
  exact hj.le.trans hLj

theorem selected_dimension_liminf_real
    (exponent error dimension : ℕ → ℝ) (target D : ℝ)
    (hExponent : Tendsto exponent atTop (𝓝 target))
    (hError : Tendsto error atTop (𝓝 0))
    (hLower : ∀ᶠ j in atTop, exponent j-error j ≤ dimension j)
    (hUpper : ∀ᶠ j in atTop, dimension j ≤ D) :
    target ≤ Filter.liminf dimension atTop := by
  have hEnvelope := selected_dimension_lower_envelope exponent error dimension target
    hExponent hError hLower
  have hBB : IsBoundedUnder (· ≥ ·) atTop dimension :=
    ⟨target-1, hEnvelope 1 zero_lt_one⟩
  have hBU : IsBoundedUnder (· ≤ ·) atTop dimension := ⟨D, hUpper⟩
  apply (le_liminf_iff' hBU.isCobounded_flip hBB).2
  intro y hy
  filter_upwards [hEnvelope (target-y) (sub_pos.mpr hy)] with j hj
  linarith only [hj]

theorem selected_dimension_liminf_ennreal
    (exponent error dimension : ℕ → ℝ) (target : ℝ)
    (hExponent : Tendsto exponent atTop (𝓝 target))
    (hError : Tendsto error atTop (𝓝 0))
    (hLower : ∀ᶠ j in atTop, exponent j-error j ≤ dimension j) :
    ENNReal.ofReal target ≤ Filter.liminf (fun j => ENNReal.ofReal (dimension j)) atTop := by
  have hSub := hExponent.sub hError
  simp only [sub_zero] at hSub
  have hENN := (ENNReal.continuous_ofReal.tendsto target).comp hSub
  have hLE : ∀ᶠ j in atTop,
      ENNReal.ofReal (exponent j-error j) ≤ ENNReal.ofReal (dimension j) :=
    hLower.mono (fun _ hj => ENNReal.ofReal_le_ofReal hj)
  calc
    ENNReal.ofReal target = Filter.liminf (fun j => ENNReal.ofReal (exponent j-error j)) atTop :=
      hENN.liminf_eq.symm
    _ ≤ Filter.liminf (fun j => ENNReal.ofReal (dimension j)) atTop := liminf_le_liminf hLE

end HarmonicMeasure.WitnessEntropy

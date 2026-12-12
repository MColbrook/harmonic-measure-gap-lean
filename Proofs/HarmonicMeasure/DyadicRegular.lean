module

public import HarmonicMeasure.DyadicJumps
public import HarmonicMeasure.TailMinima

@[expose] public section


/-! Actual regular dyadic levels are Borel. The actual information lower
bound proves coercivity almost everywhere, so regularity agrees with attaining
the actual tail infimum used in the manuscript. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def dyadicDrift (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (x : GridSpace d) (j : ℕ) : ℝ :=
  dyadicInformation d j μ x-t*(j : ℝ)

def dyadicRegular (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (j : ℕ) : Set (GridSpace d) :=
  {x | ∀ k,j≤k → dyadicDrift d μ t x j≤dyadicDrift d μ t x k}

 theorem measurable_dyadicDrift (d j : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) :
    Measurable (fun x => dyadicDrift d μ t x j) :=
  (measurable_dyadicInformation d j μ).sub_const _

 theorem measurableSet_dyadicRegular (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ) (j : ℕ) :
    MeasurableSet (dyadicRegular d μ t j) := by
  have heq : dyadicRegular d μ t j=⋂ k : ℕ,
      {x | j≤k → dyadicDrift d μ t x j≤dyadicDrift d μ t x k} := by ext x;simp [dyadicRegular]
  rw [heq]
  apply MeasurableSet.iInter
  intro k
  by_cases hk : j≤k
  · simpa only [hk,true_implies] using
      measurableSet_le (measurable_dyadicDrift d j μ t) (measurable_dyadicDrift d k μ t)
  · simp [hk]

 theorem ae_dyadicDrift_tendsto (d : ℕ) (hd : 0<d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (C s : ℝ) (hC : 0<C)
    (hg : ∀ x r,0<r → μ (Metric.closedBall x r)≤ENNReal.ofReal (C*r^s))
    (t : ℝ) (hst : t<s) :
    ∀ᵐ x ∂μ,Tendsto (dyadicDrift d μ t x) atTop atTop := by
  let B : ℝ := Real.log (C*(Real.sqrt d)^s)/Real.log 2
  filter_upwards [ae_dyadicInformation_lower d hd μ C s hC hg] with x hx
  apply tendsto_atTop.mpr
  intro a
  obtain ⟨N,hN⟩ := exists_nat_gt ((a+B)/(s-t))
  have hN' : a+B<(N : ℝ)*(s-t) := (div_lt_iff₀ (sub_pos.mpr hst)).mp hN
  filter_upwards [eventually_ge_atTop N] with j hj
  have hj' : (N : ℝ)≤j := by exact_mod_cast hj
  have hm := mul_le_mul_of_nonneg_right hj' (sub_pos.mpr hst).le
  have hl := hx j
  change s*(j : ℝ)-B≤dyadicInformation d j μ x at hl
  unfold dyadicDrift
  linarith

 theorem mem_dyadicRegular_iff_tailMinimum (d : ℕ) (μ : Measure (GridSpace d)) (t : ℝ)
    (j : ℕ) (x : GridSpace d) (hb : Tendsto (dyadicDrift d μ t x) atTop atTop) :
    x∈dyadicRegular d μ t j ↔
      tailMinimum (dyadicDrift d μ t x) j=dyadicDrift d μ t x j := by
  constructor
  · intro h
    exact tailMinimum_eq_of_minimizer _ le_rfl h
  · intro h k hjk
    rw [←h]
    exact tailMinimum_le _ hb hjk

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.DyadicBallGrowth
public import HarmonicMeasure.DyadicRegularCoefficient

@[expose] public section


/-! A genuine normalized restriction to regular points has actual uniform
ball growth. Its coefficient is quantitatively controlled by the actual
conditional regular mass; no Frostman witness is an assumption. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem regularCellProbability_closedBall_growth (d : ℕ) (μ : Measure (GridSpace d))
    [IsFiniteMeasure μ] (t : ℝ) (ht : 0<t) (j : ℕ) (a : Fin d → ℤ)
    (hcell : μ (regularCell d μ t j a)≠0) :
    ∀ x r,0<r →
      (regularCellProbability d μ t j a hcell : Measure (GridSpace d)) (Metric.closedBall x r)≤
        ENNReal.ofReal (((5 : ℝ)^d*(2 : ℝ)^t*
          (μ (dyadicCube d j a)/μ (regularCell d μ t j a)).toReal)*(r/dyadicRadius j)^t) := by
  exact closedBall_growth_of_dyadic d _ j t ht _
    (regularCell_coefficient_ge_one d μ t j a hcell)
    (regularCell_coefficient_ne_top d μ t j a hcell)
    (regularCellProbability_dyadic_bound d μ t j a hcell)

 theorem useful_regularCellProbability_closedBall_growth (d : ℕ)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ] (t : ℝ) (ht : 0<t)
    (j : ℕ) (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d)
    (hx : x∈dyadicUsefulRegular d μ t j β) :
    ∀ y r,0<r →
      (regularCellProbability d μ t j (dyadicIndex d j x)
        (regularCell_mass_ne_zero_of_useful d μ t j β hβ x hx) : Measure (GridSpace d))
        (Metric.closedBall y r)≤
      ENNReal.ofReal (((5 : ℝ)^d*(2 : ℝ)^t*(β⁻¹).toReal)*(r/dyadicRadius j)^t) := by
  have hcell := regularCell_mass_ne_zero_of_useful d μ t j β hβ x hx
  have hcoeff := regularCell_coefficient_le_inv_threshold d μ t j β hβ x hx
  have hreal := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hβ.ne') hcoeff
  intro y r hr
  have hrad : 0≤(r/dyadicRadius j)^t :=
    Real.rpow_nonneg (div_nonneg hr.le (dyadicRadius_pos j).le) t
  have hfac : 0≤(5 : ℝ)^d*(2 : ℝ)^t := by positivity
  exact (regularCellProbability_closedBall_growth d μ t ht j _ hcell y r hr).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hreal hfac) hrad))

end HarmonicMeasure.Approximation

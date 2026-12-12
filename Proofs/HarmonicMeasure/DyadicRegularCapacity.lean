module

public import HarmonicMeasure.DyadicRegularBallGrowth
public import HarmonicMeasure.CapacityCoefficient
public import HarmonicMeasure.GrowthCapacity

@[expose] public section


/-! Actual Newtonian capacity lower bounds at every useful dyadic level.
The witnessing probability is the normalized restriction to actual regular
points. The constant depends only on dimension and the chosen exponent. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def regularCapacityConstant (d : ℕ) (t : ℝ) : ℝ :=
  ((newtonianCoefficient d).toReal*
    (1+(5 : ℝ)^d*(2 : ℝ)^t*((d-2 : ℕ) : ℝ)/(t-((d-2 : ℕ) : ℝ))))⁻¹

 theorem regularCapacityConstant_pos (d : ℕ) (hd : 3≤d) (t : ℝ)
    (ht : ((d-2 : ℕ) : ℝ)<t) : 0<regularCapacityConstant d t := by
  have hc : 0<(newtonianCoefficient d).toReal :=
    ENNReal.toReal_pos (newtonianCoefficient_pos d).ne' (newtonianCoefficient_ne_top d hd)
  have hden : 0<t-((d-2 : ℕ) : ℝ) := sub_pos.mpr ht
  unfold regularCapacityConstant
  positivity

 theorem useful_newtonianCapacityOn_lower (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (E : Set (GridSpace d)) (hE : MeasurableSet E) (hfull : μ Eᶜ=0)
    (t : ℝ) (ht : ((d-2 : ℕ) : ℝ)<t) (j : ℕ)
    (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d)
    (hx : x∈dyadicUsefulRegular d μ t j β) :
    ENNReal.ofReal (regularCapacityConstant d t*β.toReal*(dyadicRadius j)^(d-2))≤
      newtonianCapacityOn d (E∩Metric.closedBall x (Real.sqrt d*dyadicRadius j)) := by
  have htpos : 0<t := (Nat.cast_nonneg (d-2)).trans_lt ht
  have hcell := regularCell_mass_ne_zero_of_useful d μ t j β hβ x hx
  let ν := regularCellProbability d μ t j (dyadicIndex d j x) hcell
  have hβ1 : β≤1 := hx.2.trans (dyadicRegularProbability_le_one d μ t j x)
  have hβfin : β≠∞ := ne_of_lt (hβ1.trans_lt (by simp))
  have hb : 0<β.toReal := ENNReal.toReal_pos hβ.ne' hβfin
  have hb1 : β.toReal≤1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞)≠∞) hβ1
  have hcarried : (ν : Measure (GridSpace d))
      (E∩Metric.closedBall x (Real.sqrt d*dyadicRadius j))ᶜ=0 := by
    rw [compl_inter]
    apply measure_union_null
    · exact regularCellProbability_carried_source d μ t j _ hcell E hfull
    · simpa only [dyadicRadius_eq_zpow] using
        regularCellProbability_carried_ball d μ t j _ hcell (mem_own_dyadicCube d j x)
  have hg := useful_regularCellProbability_closedBall_growth d μ t htpos j β hβ x hx
  have hcap := newtonianCapacityOn_lower_of_scaled_ball_growth d hd (ν : Measure (GridSpace d))
    (E∩Metric.closedBall x (Real.sqrt d*dyadicRadius j))
    (hE.inter Metric.isClosed_closedBall.measurableSet) hcarried
    t ht ((5 : ℝ)^d*(2 : ℝ)^t*(β⁻¹).toReal) (dyadicRadius j)
    (by positivity) (dyadicRadius_pos j) hg
  have hc : 0<(newtonianCoefficient d).toReal :=
    ENNReal.toReal_pos (newtonianCoefficient_pos d).ne' (newtonianCoefficient_ne_top d hd)
  have hco := regular_capacity_coefficient (newtonianCoefficient d).toReal
    ((5 : ℝ)^d*(2 : ℝ)^t) ((d-2 : ℕ) : ℝ) t β.toReal (dyadicRadius j) (d-2)
    hc (by positivity) (Nat.cast_nonneg _) ht hb hb1 (dyadicRadius_pos j)
  apply hco.trans
  simpa only [ENNReal.ofReal_toReal (newtonianCoefficient_ne_top d hd),ENNReal.toReal_inv] using hcap

end HarmonicMeasure.Approximation

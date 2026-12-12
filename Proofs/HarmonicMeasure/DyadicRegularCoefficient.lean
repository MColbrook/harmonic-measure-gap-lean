module

public import HarmonicMeasure.DyadicRegularRestriction
public import HarmonicMeasure.DyadicUsefulLevels

@[expose] public section


/-! The exact normalizing coefficient of the actual regular-cell probability
is the inverse of the actual conditional regular mass. A useful level gives
positive normalizing mass and bounds that coefficient by the threshold inverse. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

 theorem regularCell_mass_ne_zero_of_useful (d : ℕ) (μ : Measure (GridSpace d))
    (t : ℝ) (j : ℕ) (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d)
    (hx : x∈dyadicUsefulRegular d μ t j β) :
    μ (regularCell d μ t j (dyadicIndex d j x))≠0 := by
  intro hzero
  have hu : dyadicRegularProbability d μ t j x=0 := by
    change μ (regularCell d μ t j (dyadicIndex d j x))/dyadicMass d j μ x=0
    rw [hzero,ENNReal.zero_div]
  have hh := hx.2
  change β≤dyadicRegularProbability d μ t j x at hh
  rw [hu] at hh
  exact not_lt_of_ge hh hβ

 theorem regularCell_coefficient_ge_one (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) (hcell : μ (regularCell d μ t j a)≠0) :
    1≤μ (dyadicCube d j a)/μ (regularCell d μ t j a) := by
  have hnum : μ (regularCell d μ t j a)≤μ (dyadicCube d j a) := measure_mono inter_subset_left
  apply (ENNReal.le_div_iff_mul_le (Or.inl hcell) (Or.inl (measure_ne_top μ _))).mpr
  simpa only [one_mul] using hnum

 theorem regularCell_coefficient_eq_inv_probability (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (a : Fin d → ℤ) (hcell : μ (regularCell d μ t j a)≠0)
    (x : GridSpace d) (hx : x∈dyadicCube d j a) :
    μ (dyadicCube d j a)/μ (regularCell d μ t j a)=(dyadicRegularProbability d μ t j x)⁻¹ := by
  have hindex : dyadicIndex d j x=a := hx
  dsimp only [dyadicRegularProbability,dyadicMass]
  rw [hindex]
  change μ (dyadicCube d j a)/μ (regularCell d μ t j a)=
    (μ (regularCell d μ t j a)/μ (dyadicCube d j a))⁻¹
  rw [div_eq_mul_inv,div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hcell) (Or.inl (measure_ne_top μ _)),inv_inv]
  exact mul_comm _ _

 theorem regularCell_coefficient_le_inv_threshold (d : ℕ) (μ : Measure (GridSpace d)) [IsFiniteMeasure μ]
    (t : ℝ) (j : ℕ) (β : ℝ≥0∞) (hβ : 0<β) (x : GridSpace d)
    (hx : x∈dyadicUsefulRegular d μ t j β) :
    μ (dyadicCube d j (dyadicIndex d j x))/μ (regularCell d μ t j (dyadicIndex d j x))≤β⁻¹ := by
  have hcell := regularCell_mass_ne_zero_of_useful d μ t j β hβ x hx
  rw [regularCell_coefficient_eq_inv_probability d μ t j _ hcell x rfl]
  exact ENNReal.inv_le_inv.mpr hx.2

end HarmonicMeasure.Approximation

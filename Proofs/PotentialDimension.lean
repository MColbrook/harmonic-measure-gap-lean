module

public import PotentialGrowth
public import HarmonicMeasure.MeasureGrowthScaled

@[expose] public section


/-!
The actual finite-energy dimension lower bound, using the independently
developed measure/Hausdorff ball-growth theorems with their genuine definitions.
This proves the d-2 lower bound needed in the approximation theorem's base case.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace HarmonicMeasure.Potential

theorem finiteNewtonianEnergy_absolutelyContinuous_hausdorff
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hE : newtonianEnergy d μ ≠ ∞) :
    μ ≪ Measure.hausdorffMeasure (((d - 2 : ℕ) : NNReal) : ℝ) := by
  have hq : 0 < (((d - 2 : ℕ) : NNReal) : ℝ) := by
    exact_mod_cast (show 0 < d - 2 by omega)
  exact HarmonicMeasure.absolutelyContinuous_hausdorff_of_countable_scaled_ball_growth
    μ (potentialLevel d μ) (potentialLevel_measurable d μ) hq
    (fun _ => 1) (potentialGrowthCoefficient d) (fun _ => zero_lt_one)
    (potentialGrowthCoefficient_ne_zero d hd) (potentialGrowthCoefficient_ne_top d)
    (potentialLevels_full_measure d μ hE)
    (fun N x hx r hr _ => potentialLevel_ball_growth d hd μ N x hx r hr)

theorem finiteNewtonianEnergy_dimension_lower_nat
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hE : newtonianEnergy d μ ≠ ∞) :
    ((d - 2 : ℕ) : ℝ≥0∞) ≤ HarmonicMeasure.upperHausdorffDim μ := by
  have hq : 0 < (((d - 2 : ℕ) : NNReal) : ℝ) := by
    exact_mod_cast (show 0 < d - 2 by omega)
  exact HarmonicMeasure.le_upperHausdorffDim_of_countable_scaled_ball_growth
    μ hμ (potentialLevel d μ) (potentialLevel_measurable d μ) hq
    (fun _ => 1) (potentialGrowthCoefficient d) (fun _ => zero_lt_one)
    (potentialGrowthCoefficient_ne_zero d hd) (potentialGrowthCoefficient_ne_top d)
    (potentialLevels_full_measure d μ hE)
    (fun N x hx r hr _ => potentialLevel_ball_growth d hd μ N x hx r hr)

theorem finiteNewtonianEnergy_dimension_lower
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (hE : newtonianEnergy d μ ≠ ∞) :
    ENNReal.ofReal ((d : ℝ) - 2) ≤ HarmonicMeasure.upperHausdorffDim μ := by
  have he : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    exact_mod_cast (Nat.cast_sub (show 2 ≤ d by omega) :
      ((d - 2 : ℕ) : ℝ) = (d : ℝ) - (2 : ℕ))
  rw [← he]
  simpa only [ENNReal.ofReal_natCast] using finiteNewtonianEnergy_dimension_lower_nat d hd μ hμ hE

/-- An actual compact equilibrium probability with the manuscript's d-2 dimension lower bound. -/
theorem exists_newtonian_equilibrium_dimension_lower (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Euclidean d)) (hK : IsCompact K) (hcap : newtonianCapacityOn d K ≠ 0) :
    ∃ μ : ProbabilityMeasure (Euclidean d),
      (μ : Measure (Euclidean d)) Kᶜ = 0 ∧
      newtonianEnergy d (μ : Measure (Euclidean d)) = (newtonianCapacityOn d K)⁻¹ ∧
      ENNReal.ofReal ((d : ℝ) - 2) ≤ HarmonicMeasure.upperHausdorffDim (μ : Measure (Euclidean d)) ∧
      ∀ ν : ProbabilityMeasure (Euclidean d), (ν : Measure (Euclidean d)) Kᶜ = 0 →
        newtonianEnergy d (μ : Measure (Euclidean d)) ≤ newtonianEnergy d (ν : Measure (Euclidean d)) := by
  have hne := nonempty_of_newtonianCapacityOn_ne_zero d K hcap
  obtain ⟨μ, hsupport, henergy⟩ := exists_ambient_newtonian_equilibrium d K hK hne
  have hμ : (μ : Measure (Euclidean d)) ≠ 0 := by
    intro hz
    have hm : (μ : Measure (Euclidean d)) univ = 1 := measure_univ
    have hfalse : (0 : ℝ≥0∞) = 1 := by simpa [hz] using hm
    exact zero_ne_one hfalse
  have hE : newtonianEnergy d (μ : Measure (Euclidean d)) ≠ ∞ := by
    rw [henergy]
    exact ENNReal.inv_ne_top.mpr hcap
  refine ⟨μ, hsupport, henergy, finiteNewtonianEnergy_dimension_lower d hd μ hμ hE, ?_⟩
  intro ν hν
  rw [henergy]
  exact newtonianMinimum_le_energy_of_supported d K hK.isClosed.measurableSet ν hν

end HarmonicMeasure.Potential



module

public import HarmonicMeasure.NewtonianBallComparison
public import BrownianHittingProbability

@[expose] public section


/-! Actual Brownian ever-hit mass bounds in arbitrary translated ball
coordinates. These follow from the proved actual hitting-potential identity,
not an assumed Brownian/capacity comparison. Killing at the outer sphere and
the capacity-band iteration are separate subsequent steps. -/
noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat

theorem brownian_hit_mass_bounds_of_subset_closedBall (d : ℕ) (hd : 3 ≤ d)
    (A : Set (Ambient d)) (hA : IsCompact A) (c : Ambient d) (r : ℝ)
    (hAball : A⊆Metric.closedBall c r) (x : Ambient d) (hx : r < dist x c) :
    newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (dist x c+r))^(d-2) ≤
      brownianExitLaw d Aᶜ hA.isClosed.isOpen_compl x univ ∧
    brownianExitLaw d Aᶜ hA.isClosed.isOpen_compl x univ ≤
      newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (dist x c-r))^(d-2) := by
  have hxA : x∉A := fun h => not_le_of_gt hx (Metric.mem_closedBall.mp (hAball h))
  rw [brownianExitLaw_mass_eq_canonical_potential d hd A hA hxA]
  exact canonicalPotential_bounds_of_subset_closedBall d hd A hA c r hAball x

end HarmonicMeasure.Heat

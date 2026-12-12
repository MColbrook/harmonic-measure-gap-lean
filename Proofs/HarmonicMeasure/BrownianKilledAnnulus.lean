module

public import HarmonicMeasure.BrownianAnnularBounds
public import HarmonicMeasure.BrownianRestartHitting

@[expose] public section


/-! Actual hitting before the outer sphere: the potential lower bound at
the inner sphere loses at most the actual potential upper bound at the
outer sphere. The outer multiplier is the explicit fixed value four. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_hit_before_outer_ball_additive (d : ℕ) (hd : 3 ≤ d)
    (A : Set (Ambient d)) (hA : IsCompact A) (c : Ambient d)
    {R : ℝ} (hR : 0 < R) (hAball : A⊆Metric.closedBall c (R/4))
    (x : Ambient d) (hx : dist x c=R) :
    newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (5*R/4))^(d-2) ≤
      brownianMotionE x {ω | ContinuousPath.exitTime Aᶜ ω <
        ContinuousPath.exitTime (Metric.ball c (4*R)) ω}+
      newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (15*R/4))^(d-2) := by
  have hxV : x∈Metric.ball c (4*R) := by rw [Metric.mem_ball,hx];linarith
  have hInner := (brownian_hit_mass_bounds_of_subset_closedBall d hd A hA c (R/4) hAball x
    (by rw [hx];linarith)).1
  have hUpper : ∀ y∈frontier (Metric.ball c (4*R)),
      brownianExitLaw d Aᶜ hA.isClosed.isOpen_compl y univ ≤
        newtonianCoefficient d*newtonianCapacityOn d A/(ENNReal.ofReal (15*R/4))^(d-2) := by
    intro y hy
    have hdist : dist y c=4*R := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hy)
    have hb := (brownian_hit_mass_bounds_of_subset_closedBall d hd A hA c (R/4) hAball y
      (by rw [hdist];linarith)).2
    simpa only [hdist,show 4*R-R/4=15*R/4 by ring] using hb
  have hKill := brownian_hit_mass_le_before_exit_add_outer_bound d A (Metric.ball c (4*R))
    hA.isClosed Metric.isOpen_ball x hxV _ hUpper
  apply le_trans ?_ hKill
  simpa only [hx,show R+R/4=5*R/4 by ring] using hInner

end HarmonicMeasure.Heat

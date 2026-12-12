module

public import HarnackFamily
public import BrownianHittingHarnack
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section


/-! A genuine uniform comparison on surrounding spheres. Compactness and
connectedness propagate the actual local Brownian Harnack estimate. The
constant is chosen before the open domain and Borel landing set. This is a
coarse comparison, and does not claim the paper's near-one error estimate.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped Topology

namespace HarmonicMeasure.Potential

def unitSphereLocalComparison (d : ℕ) (f : Euclidean d → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ ∀ x ∈ sphere (0 : Euclidean d) 1,
    ∀ y ∈ sphere (0 : Euclidean d) 1, dist y x < (1/32 : ℝ) →
      f y ≤ (4 : ℝ)^d * f x ∧ f x ≤ (4 : ℝ)^d * f y

theorem exists_unitSphere_comparison_constant (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : Euclidean d → ℝ, unitSphereLocalComparison d f →
      ∀ x ∈ sphere (0 : Euclidean d) 1,
      ∀ y ∈ sphere (0 : Euclidean d) 1, f x ≤ C * f y := by
  let J := {f : Euclidean d → ℝ // unitSphereLocalComparison d f}
  let F : J → Euclidean d → ℝ := fun f => f.1
  have hrank : 1 < Module.rank ℝ (Euclidean d) :=
    Module.one_lt_rank_of_one_lt_finrank (by simpa [Euclidean] using (show 1 < d by omega))
  have hconn := isConnected_sphere hrank (0 : Euclidean d) (by norm_num : (0 : ℝ) ≤ 1)
  obtain ⟨C,hC,hCmp⟩ := uniform_comparison_of_local_comparison F
    (fun f x => f.2.1 x) (sphere (0 : Euclidean d) 1) (isCompact_sphere _ _)
    hconn.isPreconnected hconn.nonempty (by
      intro x hx
      refine ⟨(4 : ℝ)^d,one_le_pow₀ (by norm_num),?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by norm_num : (0 : ℝ) < 1/32)),
        self_mem_nhdsWithin] with y hy hyC
      exact fun f => f.2.2 x hx y hyC (mem_ball.mp hy))
  exact ⟨C,hC,fun f hf x hx y hy => hCmp x hx y hy ⟨f,hf⟩⟩

end HarmonicMeasure.Potential
namespace HarmonicMeasure.Heat

theorem hittingProbability_unitSphere_local_comparison (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (hAnn : {z : Ambient d | (1/2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} ⊆ U) :
    unitSphereLocalComparison d (hittingProbability d U hU A) := by
  refine ⟨fun x => (hittingProbability_bounds d U hU A x).1,?_⟩
  intro x hx y hy hxy
  have hballs (z : Ambient d) (hz : z ∈ sphere (0 : Ambient d) 1) :
      ball z (4*(1/16 : ℝ)) ⊆ U := by
    intro w hw
    apply hAnn
    have hzn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hdw := mem_ball.mp hw
    have h1 := dist_triangle w z (0 : Ambient d)
    have h2 := dist_triangle z w (0 : Ambient d)
    simp only [dist_zero_right,dist_comm z w] at h1 h2
    constructor <;> linarith
  constructor
  · apply hittingProbability_point_le_center d hd U hU A hA x (1/16) (by norm_num) (hballs x hx) y
    apply mem_closedBall.mpr
    linarith
  · apply hittingProbability_point_le_center d hd U hU A hA y (1/16) (by norm_num) (hballs y hy) x
    apply mem_closedBall.mpr
    rw [dist_comm]
    linarith

theorem exists_hittingProbability_unitSphere_comparison_constant (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (U : Set (Ambient d)) (hU : IsOpen U),
      {z : Ambient d | (1/2 : ℝ) < ‖z‖ ∧ ‖z‖ < 2} ⊆ U →
      ∀ (A : Set (Ambient d)), MeasurableSet A →
      ∀ x ∈ sphere (0 : Ambient d) 1, ∀ y ∈ sphere (0 : Ambient d) 1,
        hittingProbability d U hU A x ≤ C * hittingProbability d U hU A y := by
  obtain ⟨C,hC,hCmp⟩ := exists_unitSphere_comparison_constant d (by omega)
  exact ⟨C,hC,fun U hU hAnn A hA => hCmp _
    (hittingProbability_unitSphere_local_comparison d hd U hU A hA hAnn)⟩

end HarmonicMeasure.Heat

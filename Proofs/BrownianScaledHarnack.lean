module

public import BrownianAnnularHarnack

@[expose] public section


/-! Scale- and centre-uniform actual Brownian Harnack comparison. Only the
proved local spatial Harnack estimate is rescaled; no stochastic scaling
invariance or unproved identification of transformed Brownian paths is used.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped Topology

namespace HarmonicMeasure.Heat

theorem exists_hittingProbability_scaledSphere_comparison_constant (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (c : Ambient d) (r : ℝ), 0 < r →
      ∀ (U : Set (Ambient d)) (hU : IsOpen U),
      {z : Ambient d | r/2 < dist z c ∧ dist z c < 2*r} ⊆ U →
      ∀ (A : Set (Ambient d)), MeasurableSet A →
      ∀ x ∈ sphere c r, ∀ y ∈ sphere c r,
        hittingProbability d U hU A x ≤ C * hittingProbability d U hU A y := by
  obtain ⟨C,hC,hCmp⟩ := exists_unitSphere_comparison_constant d (by omega)
  refine ⟨C,hC,?_⟩
  intro c r hr U hU hAnn A hA x hx y hy
  let f : Ambient d → ℝ := fun z => hittingProbability d U hU A (c+r•z)
  have hlin (v w : Ambient d) : dist (c+r•v) (c+r•w) = r*dist v w := by
    rw [dist_eq_norm, show (c+r•v)-(c+r•w) = r•(v-w) by module,
      norm_smul, Real.norm_of_nonneg hr.le]
    rfl
  have hf : unitSphereLocalComparison d f := by
    refine ⟨fun z => (hittingProbability_bounds d U hU A _).1,?_⟩
    intro v hv w hw hvw
    have hrad (z : Ambient d) (hz : z ∈ sphere (0 : Ambient d) 1) : dist (c+r•z) c = r := by
      rw [dist_eq_norm,show c+r•z-c=r•z by abel, norm_smul,
        Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp hz, mul_one]
    have hballs (z : Ambient d) (hz : z ∈ sphere (0 : Ambient d) 1) :
        ball (c+r•z) (4*(r/16)) ⊆ U := by
      intro a ha
      apply hAnn
      have hza := mem_ball.mp ha
      have h1 := dist_triangle a (c+r•z) c
      have h2 := dist_triangle (c+r•z) a c
      rw [hrad z hz] at h1 h2
      rw [dist_comm (c+r•z) a] at h2
      constructor <;> linarith
    have hdist : dist (c+r•w) (c+r•v) < r/32 := by
      rw [hlin]
      nlinarith
    constructor
    · apply hittingProbability_point_le_center d hd U hU A hA (c+r•v) (r/16)
        (by positivity) (hballs v hv) (c+r•w)
      exact mem_closedBall.mpr (by linarith)
    · apply hittingProbability_point_le_center d hd U hU A hA (c+r•w) (r/16)
        (by positivity) (hballs w hw) (c+r•v)
      apply mem_closedBall.mpr
      rw [dist_comm]
      linarith
  let v : Ambient d := r⁻¹•(x-c)
  let w : Ambient d := r⁻¹•(y-c)
  have hv : v ∈ sphere (0 : Ambient d) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖r⁻¹•(x-c)‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←dist_eq_norm,
      mem_sphere.mp hx, inv_mul_cancel₀ hr.ne']
  have hw : w ∈ sphere (0 : Ambient d) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖r⁻¹•(y-c)‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),←dist_eq_norm,
      mem_sphere.mp hy, inv_mul_cancel₀ hr.ne']
  have hvx : c+r•v=x := by
    dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  have hwy : c+r•w=y := by
    dsimp [w]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    abel
  have hh := hCmp f hf v hv w hw
  simpa only [f,hvx,hwy] using hh

end HarmonicMeasure.Heat

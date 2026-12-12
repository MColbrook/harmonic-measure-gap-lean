module

public import WeakGradientConvolution
public import CapacityAffineEnergy

@[expose] public section


/-!
# Actual expanding Dirichlet cutoffs

A fixed genuine smooth bump with inner radius one and outer radius two is
dilated using the actual gradient scaling proved in the attributed MIT
Akman port. Compactness supplies one actual finite bound for the fixed
gradient. All scale, support, plateau and gradient statements are proved
for the resulting actual functions, including vanishing gradients on both
constant regions.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential

def unitDirichletBump (d : ℕ) : ContDiffBump (0 : FluxSpace d) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def dirichletCutoff (d : ℕ) (R : ℝ) : FluxSpace d → ℝ :=
  BMCompactCapacityV2.dilateTest R (unitDirichletBump d)

theorem dirichletCutoff_contDiff (d : ℕ) (R : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dirichletCutoff d R) :=
  BMCompactCapacityV2.contDiff_dilateTest (unitDirichletBump d).contDiff R

theorem dirichletCutoff_hasCompactSupport (d : ℕ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (dirichletCutoff d R) :=
  BMCompactCapacityV2.hasCompactSupport_dilateTest (unitDirichletBump d).hasCompactSupport hR.ne'

theorem dirichletCutoff_bounds (d : ℕ) (R : ℝ) (x : FluxSpace d) :
    0 ≤ dirichletCutoff d R x ∧ dirichletCutoff d R x ≤ 1 :=
  ⟨(unitDirichletBump d).nonneg, (unitDirichletBump d).le_one⟩

theorem dirichletCutoff_eq_one (d : ℕ) {R : ℝ} (hR : 0 < R)
    {x : FluxSpace d} (hx : ‖x‖ ≤ R) : dirichletCutoff d R x = 1 := by
  apply (unitDirichletBump d).one_of_mem_closedBall
  change dist (R⁻¹ • x) 0 ≤ 1
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hdiv : ‖x‖ / R ≤ 1 := (div_le_iff₀ hR).mpr (by simpa only [one_mul] using hx)
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

theorem dirichletCutoff_eq_zero (d : ℕ) {R : ℝ} (hR : 0 < R)
    {x : FluxSpace d} (hx : 2 * R ≤ ‖x‖) : dirichletCutoff d R x = 0 := by
  apply (unitDirichletBump d).zero_of_le_dist
  change 2 ≤ dist (R⁻¹ • x) 0
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  have hdiv : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR).mpr hx
  simpa only [div_eq_mul_inv, mul_comm] using hdiv

theorem gradient_dirichletCutoff (d : ℕ) (R : ℝ) (x : FluxSpace d) :
    gradient (dirichletCutoff d R) x =
      R⁻¹ • gradient (unitDirichletBump d : FluxSpace d → ℝ) (R⁻¹ • x) :=
  BMCompactCapacityV2.gradient_comp_const_smul (unitDirichletBump d).contDiff _ x

theorem exists_dirichletCutoff_gradient_bound (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (R : ℝ), 0 < R → ∀ x : FluxSpace d,
      ‖gradient (dirichletCutoff d R) x‖ ≤ B / R := by
  have hcont : Continuous (gradient (unitDirichletBump d : FluxSpace d → ℝ)) :=
    BMCompactCapacityV2.continuous_gradient_of_contDiff (unitDirichletBump d).contDiff
  have hc : HasCompactSupport (gradient (unitDirichletBump d : FluxSpace d → ℝ)) :=
    BMCompactCapacityV2.gradient_hasCompactSupport (unitDirichletBump d).hasCompactSupport
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hcont
  let B : ℝ := |C| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbase (x : FluxSpace d) : ‖gradient (unitDirichletBump d : FluxSpace d → ℝ) x‖ ≤ B := by
    have h := hC x
    dsimp [B]
    linarith [le_abs_self C]
  refine ⟨B, hB, ?_⟩
  intro R hR x
  rw [gradient_dirichletCutoff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
  simpa only [div_eq_mul_inv, mul_comm] using
    mul_le_mul_of_nonneg_left (hbase (R⁻¹ • x)) (inv_nonneg.mpr hR.le)

theorem gradient_dirichletCutoff_eq_zero_inner (d : ℕ) {R : ℝ} (hR : 0 < R)
    {x : FluxSpace d} (hx : ‖x‖ ≤ R) : gradient (dirichletCutoff d R) x = 0 := by
  have hone := dirichletCutoff_eq_one d hR hx
  have hmax : IsLocalMax (dirichletCutoff d R) x := Eventually.of_forall (fun y => by
    rw [hone]
    exact (dirichletCutoff_bounds d R y).2)
  unfold gradient
  rw [hmax.fderiv_eq_zero, map_zero]

theorem gradient_dirichletCutoff_eq_zero_outer (d : ℕ) {R : ℝ} (hR : 0 < R)
    {x : FluxSpace d} (hx : 2 * R ≤ ‖x‖) : gradient (dirichletCutoff d R) x = 0 := by
  have hzero := dirichletCutoff_eq_zero d hR hx
  have hmin : IsLocalMin (dirichletCutoff d R) x := Eventually.of_forall (fun y => by
    rw [hzero]
    exact (dirichletCutoff_bounds d R y).1)
  unfold gradient
  rw [hmin.fderiv_eq_zero, map_zero]

end HarmonicMeasure.Potential


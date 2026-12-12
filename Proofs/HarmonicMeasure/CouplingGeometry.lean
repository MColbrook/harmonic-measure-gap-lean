module

public import HarmonicMeasure.CoarseSites

@[expose] public section


/-! Genuine geometry for the source/target energy coupling. Original points
are in their assigned mesh balls; target points lie in the actual much smaller
first-generation image balls. The lower pair-distance and displacement
conclusions are derived, not supplied as coupling assumptions. -/
noncomputable section
open Filter Set Function Metric
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

 theorem coupling_pair_distance_lower (a b x y u v : X) (mi mj L : ℝ)
    (hmi : 0≤mi) (hmj : 0≤mj) (hL : 2≤L)
    (hsep : max mi mj≤dist a b)
    (hx : dist x a≤mi) (hy : dist y b≤mj)
    (hu : dist u a≤mi/(2*L)) (hv : dist v b≤mj/(2*L)) :
    dist x y/6≤dist u v := by
  have hD : 0≤dist a b := dist_nonneg
  have hmiD : mi≤dist a b := (le_max_left _ _).trans hsep
  have hmjD : mj≤dist a b := (le_max_right _ _).trans hsep
  have hden : 0<2*L := by linarith
  have hprod := mul_le_mul_of_nonneg_right hL hD
  have hi : mi/(2*L)≤dist a b/4 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hmiD,hprod]
  have hj : mj/(2*L)≤dist a b/4 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hmjD,hprod]
  have hu' := hu.trans hi
  have hv' := hv.trans hj
  have hab1 := dist_triangle a u b
  have hab2 := dist_triangle u v b
  rw [dist_comm a u] at hab1
  have hxy1 := dist_triangle x a y
  have hxy2 := dist_triangle a b y
  rw [dist_comm b y] at hxy2
  linarith

 theorem coupling_source_target_displacement (a x u : X) (m L : ℝ)
    (hm : 0≤m) (hL : 2≤L) (hx : dist x a≤m) (hu : dist u a≤m/(2*L)) :
    dist x u≤2*m := by
  have hden : 0<2*L := by linarith
  have hprod := mul_le_mul_of_nonneg_left (show (1 : ℝ)≤2*L by linarith) hm
  have hfrac : m/(2*L)≤m := (div_le_iff₀ hden).mpr (by simpa only [mul_one] using hprod)
  have ht := dist_triangle x a u
  rw [dist_comm a u] at ht
  linarith [hu.trans hfrac]

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.AffineSystems

@[expose] public section


/-! The exact L>=2 affine half-ball image is within one quarter of its
physical mesh of its centre. -/
noncomputable section
open Set Function Metric
open scoped NNReal
namespace HarmonicMeasure.Approximation
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem affineDilation_ball_offset_le_quarter_mesh
    (z : X) (m L : NNReal) (hm : m≠0) (hL : (2 : NNReal) ≤ L)
    {u : X} (hu : u∈Metric.closedBall 0 (1/2 : ℝ)) :
    dist (affineDilation z (m/L)
      (div_ne_zero hm (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL))) u) z ≤
        (m : ℝ)/4 := by
  have hLne : L≠0 := ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) hL)
  have hb := affineDilation_ball_bound z (m/L) (div_ne_zero hm hLne) hu
  have hb' : dist (affineDilation z (m/L) (div_ne_zero hm hLne) u) z ≤
      (m : ℝ)/(2*(L : ℝ)) := by
    simpa only [NNReal.coe_div,div_div,mul_comm (L : ℝ) 2] using hb
  have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hL
  apply hb'.trans
  apply (div_le_iff₀ (by linarith only [hLreal] : (0 : ℝ) < 2*(L : ℝ))).mpr
  nlinarith only [hLreal,m.coe_nonneg]

end HarmonicMeasure.Approximation

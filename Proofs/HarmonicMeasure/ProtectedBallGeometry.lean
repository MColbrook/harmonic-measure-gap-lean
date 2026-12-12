module

public import HarmonicMeasure.FineBallAvailability

@[expose] public section


/-! Deterministic geometry of the protected closed middle-half-ball. Actual
buffer distances exclude earlier pieces; unused middle regions exclude later
pieces; the coarse distance excludes coarse pieces. Endpoint points retained. -/
noncomputable section
open Set Function Metric
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

theorem protected_ball_earlier_distance (z y x v : X) (r R h A : ℝ)
    (hy : y∈Metric.ball z r) (hx : x∈Metric.closedBall z (R/2))
    (hGap : 2*r ≤ R) (hRh : R ≤ h) (hA : 5 ≤ A)
    (hBuffer : (A-1)*h ≤ dist y v) : 3*h < dist x v := by
  have hxy := dist_lt_band_of_nested_balls z x y r R h hx hy hGap hRh
  have hFour : (4 : ℝ) ≤ A-1 := by linarith only [hA]
  have hh : 0 ≤ h := dist_nonneg.trans hxy.le
  have hMul := mul_le_mul_of_nonneg_right hFour hh
  have ht := dist_triangle y x v
  rw [dist_comm y x] at ht
  linarith only [hxy,hBuffer,hMul,ht]

theorem protected_ball_excludes_outer_centre_piece (z x v : X) (R h : ℝ)
    (hx : x∈Metric.closedBall z (R/2)) (hv : v∉Metric.ball z R)
    (hSmall : 2*h < R) (hOffset : dist x v ≤ h) : False := by
  have hxz := Metric.mem_closedBall.mp hx
  have hvz : R ≤ dist v z := not_lt.mp hv
  have ht := dist_triangle v x z
  rw [dist_comm v x] at ht
  linarith only [hxz,hvz,hSmall,hOffset,ht]

theorem protected_ball_excludes_far_centre_piece (z y x v : X) (r R k δ : ℝ)
    (hy : y∈Metric.ball z r) (hx : x∈Metric.closedBall z (R/2))
    (hGap : 2*r ≤ R) (hRk : R ≤ k) (hkδ : 4*k ≤ δ)
    (hFar : δ ≤ dist v y) (hOffset : dist x v ≤ k) : False := by
  have hxy := dist_lt_band_of_nested_balls z x y r R k hx hy hGap hRk
  have hk : 0 ≤ k := dist_nonneg.trans hxy.le
  have ht := dist_triangle v x y
  rw [dist_comm v x] at ht
  linarith only [hxy,hk,hkδ,hFar,hOffset,ht]

theorem protected_ball_piece_centre_distance (z y x v : X) (r R h b : ℝ)
    (hy : y∈Metric.ball z r) (hx : x∈Metric.closedBall z (R/2))
    (hGap : 2*r ≤ R) (hRb : R ≤ b) (hhb : h ≤ b)
    (hOffset : dist x v ≤ h) : dist y v ≤ 2*b := by
  have hxy := dist_lt_band_of_nested_balls z x y r R b hx hy hGap hRb
  have ht := dist_triangle y x v
  rw [dist_comm y x] at ht
  linarith only [hxy,hhb,hOffset,ht]

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.FineAvailability

@[expose] public section


/-! Fine-site availability throughout the actual ball used for the hitting
comparison. Nearby points need not stay outside earlier outer buffers:
the proved distance from the earlier inner buffers already excludes every
removed earlier site and its literal three-mesh closed neighbourhood. -/
noncomputable section
open Set Filter Function Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

theorem mem_fineAvailable_of_earlier_distance (E : Set X) (V : ℕ → Set X)
    (h : ℕ → NNReal) (n : ℕ) (x : X) (hxE : x∈E) (hxV : x∈V n)
    (hDistance : ∀ j,j < n → ∀ v∈V j,3*(h j : ℝ) < dist x v) :
    x∈fineAvailable E V h n := by
  refine ⟨⟨hxE,hxV⟩,?_⟩
  intro hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hx
  rcases hj with hj | hj
  · have hb := hDistance j j.isLt x hj
    rw [dist_self] at hb
    have hp := (h j).coe_nonneg
    linarith
  · obtain ⟨v,hv⟩ := mem_iUnion.mp hj
    obtain ⟨hvsite,hvball⟩ := mem_iUnion.mp hv
    have hvV := (fineSites_subset_available E V h j hvsite).1.2
    exact (not_le_of_gt (hDistance j j.isLt v hvV)) hvball

theorem fineSites_cover_near_retained_point (E : Set X) (hE : TotallyBounded E)
    (V W : ℕ → Set X) (h : ℕ → NNReal) (hh : ∀ j,h j≠0)
    (n : ℕ) (x y : X) (b A : ℝ) (hA : 5 ≤ A)
    (hxE : x∈E) (hxV : x∈V n) (hxy : dist x y < b)
    (hb : ∀ j,j < n → b ≤ (h j : ℝ))
    (hy : ∀ j,j < n → y∉W j)
    (hBuffer : ∀ j,j < n → ∀ v∈V j,∀ u,u∉W j → (A-1)*(h j : ℝ) ≤ dist u v) :
    ∃ z∈fineSites E V h n,dist x z ≤ (h n : ℝ) := by
  apply fineSites_cover E hE V h hh n x
  apply mem_fineAvailable_of_earlier_distance E V h n x hxE hxV
  intro j hj v hv
  have hB := hBuffer j hj v hv y (hy j hj)
  have hxy' : dist y x < (h j : ℝ) := by simpa only [dist_comm] using hxy.trans_le (hb j hj)
  have ht := dist_triangle y x v
  have hFactor : (4 : ℝ) ≤ A-1 := by linarith only [hA]
  have hp := mul_le_mul_of_nonneg_right hFactor (h j).coe_nonneg
  nlinarith only [hB,hxy',ht,hp]

theorem dist_lt_band_of_nested_balls (z x y : X) (r R b : ℝ)
    (hx : x∈Metric.closedBall z (R/2)) (hy : y∈Metric.ball z r)
    (hrR : 2*r ≤ R) (hRb : R ≤ b) : dist x y < b := by
  have hX := Metric.mem_closedBall.mp hx
  have hY := Metric.mem_ball.mp hy
  have ht := dist_triangle x z y
  rw [dist_comm z y] at ht
  linarith only [hX,hY,ht,hrR,hRb]

theorem fineSites_cover_in_source_ball (E : Set X) (hE : TotallyBounded E)
    (V W : ℕ → Set X) (h : ℕ → NNReal) (hh : ∀ j,h j≠0)
    (n : ℕ) (z y : X) (r R b A : ℝ) (hA : 5 ≤ A)
    (hyBall : y∈Metric.ball z r) (hyOutside : ∀ j,j < n → y∉W j)
    (hrR : 2*r ≤ R) (hRb : R ≤ b) (hb : ∀ j,j < n → b ≤ (h j : ℝ))
    (hBallInV : Metric.ball z R⊆V n)
    (hBuffer : ∀ j,j < n → ∀ v∈V j,∀ u,u∉W j → (A-1)*(h j : ℝ) ≤ dist u v) :
    ∀ x∈E∩Metric.closedBall z (R/2),∃ v∈fineSites E V h n,dist x v ≤ (h n : ℝ) := by
  have hrp : 0 < r := dist_nonneg.trans_lt (Metric.mem_ball.mp hyBall)
  have hRp : 0 < R := by linarith only [hrp,hrR]
  intro x hx
  have hxV : x∈V n := hBallInV (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hx.2).trans_lt (by linarith only [hRp] : R/2 < R)))
  exact fineSites_cover_near_retained_point E hE V W h hh n x y b A hA hx.1 hxV
    (dist_lt_band_of_nested_balls z x y r R b hx.2 hyBall hrR hRb) hb hyOutside hBuffer

end HarmonicMeasure.Approximation

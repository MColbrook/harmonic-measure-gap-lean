module

public import RadialEnvelopeFullBudget

@[expose] public section


/-! Uniform actual compact-center bounds. The minima and maxima are taken
on genuine compact Euclidean balls, rather than supplied as desired
properties of the envelope. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem exists_actual_compact_center_bounds (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (y₀ : Ambient d) (S B : ℝ)
    (hS : 0≤S) (hB : 0≤B) :
    ∃ m M H : ℝ, 0<m ∧ 0<M ∧ 0<H ∧
      ∀ y∈Metric.closedBall y₀ S, m≤v y ∧
        ∀ z∈Metric.closedBall y (B+1), ‖gradient v z‖≤M ∧ ‖rawHessian v z‖≤H := by
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall y₀ S).exists_isMinOn
    ⟨y₀,Metric.mem_closedBall_self hS⟩ hv.continuous.continuousOn
  obtain ⟨M,hM,hgrad⟩ := exists_positive_gradient_bound d v hv y₀ (S+B+1) (by linarith)
  obtain ⟨z,hz,hmax⟩ := (isCompact_closedBall y₀ (S+B+1)).exists_isMaxOn
    ⟨y₀,Metric.mem_closedBall_self (by linarith)⟩
    (smooth_rawHessian_continuous d v hv).norm.continuousOn
  refine ⟨v x,M,‖rawHessian v z‖+1,hpos x,hM,by positivity,?_⟩
  intro y hy
  refine ⟨hmin hy,?_⟩
  intro w hw
  have hwBig : w∈Metric.closedBall y₀ (S+B+1) := by
    rw [Metric.mem_closedBall] at hw hy ⊢
    calc
      dist w y₀≤dist w y+dist y y₀ := dist_triangle _ _ _
      _ ≤ (B+1)+S := add_le_add hw hy
      _ = S+B+1 := by ring
  exact ⟨hgrad w hwBig,(hmax hwBig).trans (by linarith)⟩

end HarmonicMeasure.Contact

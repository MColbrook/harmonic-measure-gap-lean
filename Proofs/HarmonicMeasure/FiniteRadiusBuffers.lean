module

public import HarmonicMeasure.NestedBallBuffers

@[expose] public section


/-! Finite point-dependent radii yield actual open buffered covering triples.
No measurability of the chosen radii is required: arbitrary unions of balls
are open. The finite family is clipped after its last valid index. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def clippedRadius (N : ℕ) (ρ : Fin (3*N+1) → ℝ) (a : ℕ) : ℝ :=
  ρ ⟨min a (3*N),by omega⟩

 theorem clippedRadius_eq (N : ℕ) (ρ : Fin (3*N+1) → ℝ) (a : ℕ)
    (ha : a≤3*N) : clippedRadius N ρ a=ρ ⟨a,by omega⟩ := by
  simp only [clippedRadius,Nat.min_eq_left ha]

 theorem clippedRadius_monotone (N : ℕ) (ρ : Fin (3*N+1) → ℝ)
    (hρ : Monotone ρ) : Monotone (clippedRadius N ρ) := by
  intro a b hab
  apply hρ
  change min a (3*N)≤min b (3*N)
  exact min_le_min_right _ hab

 theorem exists_open_buffered_cover_of_finite_radii
    (μ : Measure X) [IsProbabilityMeasure μ] (Z : Set X)
    (N : ℕ) (hN : 0<N) (ρ : Z → Fin (3*N+1) → ℝ)
    (hmono : ∀ z,Monotone (ρ z)) (A h b : ℝ) (hA : 1≤A) (hh : 0<h)
    (hbound : ∀ z i,h≤ρ z i ∧ ρ z i≤b)
    (hgap : ∀ z i j,i < j → A*ρ z i≤ρ z j) :
    ∃ U V W : Set X,IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ Z⊆U ∧ U⊆V ∧ V⊆W ∧
      W⊆⋃ z : Z,Metric.ball (z : X) b ∧
      μ (W\U)≤ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈V,∀ w,w∉W → (A-1)*h≤dist w v := by
  let r (z : Z) := clippedRadius N (ρ z)
  have hr : ∀ z,Monotone (r z) := fun z => clippedRadius_monotone N (ρ z) (hmono z)
  have hlower : ∀ z a,h≤r z a := fun z a => (hbound z ⟨min a (3*N),by omega⟩).1
  have hstep : ∀ z a,a+1<3*N → A*r z a≤r z (a+1) := by
    intro z a ha
    dsimp only [r]
    rw [clippedRadius_eq N (ρ z) a (by omega),
      clippedRadius_eq N (ρ z) (a+1) (by omega)]
    exact hgap z ⟨a,by omega⟩ ⟨a+1,by omega⟩ (by simp)
  obtain ⟨a,ha,hU,hV,hW,hZU,hUV,hVW,hmass,hbuffer⟩ :=
    exists_open_thin_ball_triple μ Z r hr A h hA hh hlower N hN hstep
  refine ⟨ballUnion Z r a,ballUnion Z r (a+1),ballUnion Z r (a+2),
    hU,hV,hW,hZU,hUV,hVW,?_,hmass,hbuffer⟩
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨z,Metric.ball_subset_ball
    ((hbound z ⟨min (a+2) (3*N),by omega⟩).2) hz⟩

end HarmonicMeasure.Approximation

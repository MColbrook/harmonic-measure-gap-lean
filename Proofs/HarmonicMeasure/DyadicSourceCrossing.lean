module

public import HarmonicMeasure.FiniteIndexedCrossing
public import HarmonicMeasure.DescendingCapacityLevels
public import HarmonicMeasure.CapacityRealNormalization

@[expose] public section


/-! Brownian crossing for the actual source compact itself. Targets are
literal intersections with selected closed balls; their capacity weights
are exactly the source weights, without a piece-energy penalty. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

def dyadicSourceCrossingConstant (d : ℕ) : ℝ :=
  annularSurvivalConstant d/(8 : ℝ)^(d-2)

theorem dyadicSourceCrossingConstant_pos (d : ℕ) (hd : 3 ≤ d) :
    0 < dyadicSourceCrossingConstant d :=
  div_pos (annularSurvivalConstant_pos d hd) (by positivity)

theorem brownian_dyadic_source_band_crossing (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (hE : IsCompact E) (c : Ambient d)
    (a b : ℕ) (I : Finset ℕ) (hI : I⊆Finset.Icc a b)
    (hGap : ∀ i∈I,∀ j∈I,i < j → i+2 ≤ j)
    (x : Ambient d) (hx : x∈Metric.ball c (2*dyadicRadius b)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (32*dyadicRadius a)) ω <
      ContinuousPath.exitTime Eᶜ ω}).toReal ≤
      Real.exp (-dyadicSourceCrossingConstant d*
        ∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) := by
  by_cases hEmpty : I=∅
  · subst I
    simpa only [Finset.sum_empty,mul_zero,Real.exp_zero,ENNReal.toReal_one] using
      ENNReal.toReal_mono (show (1 : ENNReal)≠⊤ by simp)
        ((measure_mono (μ := brownianMotionE x) (subset_univ _)).trans_eq
          (measure_univ (μ := brownianMotionE x)))
  have hN : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  let T (j : ℕ) := E∩Metric.closedBall c (dyadicRadius j)
  let first : Fin I.card := ⟨0,hN⟩
  let last : Fin I.card := ⟨I.card-1,by omega⟩
  have hxR : x∈Metric.ball c (selectedAnnularRadius I first) :=
    Metric.ball_subset_ball
      ((by linarith only [dyadicRadius_pos b] : 2*dyadicRadius b ≤ 8*dyadicRadius b).trans
        (selectedAnnularRadius_bounds I a b hI first).1) hx
  have hOuter : 4*selectedAnnularRadius I last ≤ 32*dyadicRadius a := by
    have hb := (selectedAnnularRadius_bounds I a b hI last).2
    linarith only [hb]
  have hTargets (i : Fin I.card) : T (descendingCapacityLevel I i)⊆
      Metric.closedBall c (selectedAnnularRadius I i/4) := by
    apply inter_subset_right.trans
    apply Metric.closedBall_subset_closedBall
    dsimp only [selectedAnnularRadius]
    linarith only [dyadicRadius_pos (descendingCapacityLevel I i)]
  have hStop := brownian_finite_indexed_capacity_crossing d hd E hE.isClosed c I.card hN
    (selectedAnnularRadius I) (selectedAnnularRadius_pos I) (selectedAnnularRadius_gap I hGap)
    (fun i => T (descendingCapacityLevel I i))
    (fun i => hE.inter_right isClosed_closedBall) (fun i => inter_subset_left) hTargets x hxR
  have hEvent : {ω : ContinuousPath (Ambient d) |
      ContinuousPath.exitTime (Metric.ball c (32*dyadicRadius a)) ω < ContinuousPath.exitTime Eᶜ ω}⊆
      {ω | ContinuousPath.exitTime (Metric.ball c (4*selectedAnnularRadius I last)) ω <
        ContinuousPath.exitTime Eᶜ ω} := by
    intro ω hω
    exact (path_exitTime_mono (Metric.ball_subset_ball hOuter) ω).trans_lt hω
  have hProb := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) _) (measure_mono hEvent)
  have hEach (i : Fin I.card) :
      (newtonianCapacityOn d (T (descendingCapacityLevel I i))).toReal/(selectedAnnularRadius I i)^(d-2)=
      (1/(8 : ℝ)^(d-2))*(normalizedCapacityTerm d E c 1 (descendingCapacityLevel I i)).toReal := by
    rw [normalizedCapacityTerm_toReal_eq_div_power]
    dsimp only [T,selectedAnnularRadius]
    rw [mul_pow]
    field_simp [(dyadicRadius_pos (descendingCapacityLevel I i)).ne']
  have hSum : (∑ i : Fin I.card,
      (newtonianCapacityOn d (T (descendingCapacityLevel I i))).toReal/(selectedAnnularRadius I i)^(d-2))=
      (1/(8 : ℝ)^(d-2))*(∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) := by
    calc
      _ = ∑ i : Fin I.card,(1/(8 : ℝ)^(d-2))*
          (normalizedCapacityTerm d E c 1 (descendingCapacityLevel I i)).toReal :=
        Finset.sum_congr rfl (fun i _ => hEach i)
      _ = _ := by
        rw [←Finset.mul_sum,sum_descendingCapacityLevel I
          (fun j => (normalizedCapacityTerm d E c 1 j).toReal)]
  rw [hSum] at hStop
  have hExp : -annularSurvivalConstant d*((1/(8 : ℝ)^(d-2))*
      (∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal))=
      -dyadicSourceCrossingConstant d*(∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) := by
    unfold dyadicSourceCrossingConstant
    ring
  rw [hExp] at hStop
  exact hProb.trans hStop

end HarmonicMeasure.Heat

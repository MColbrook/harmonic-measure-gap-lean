module

public import HarmonicMeasure.DyadicSourceCrossing

@[expose] public section


/-! Deleting seven endpoint levels gives a real source hitting estimate
from twice the inner radius. It covers points on an approximation piece,
not only points already inside the source's inner ball. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_trimmed_source_band_crossing (d : ℕ) (hd : 3 ≤ d)
    (E : Set (Ambient d)) (hE : IsCompact E) (c : Ambient d)
    (a b : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (hTotal : ENNReal.ofReal w ≤ ∑ j∈Finset.Icc a b,normalizedCapacityTerm d E c 1 j)
    (x : Ambient d) (hx : x∈Metric.ball c (2*dyadicRadius b)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (dyadicRadius a/2)) ω <
      ContinuousPath.exitTime Eᶜ ω}).toReal ≤
      Real.exp (-dyadicSourceCrossingConstant d*((w-14*capacityWeightBound d)/2)) := by
  obtain ⟨r,hr,hWeight,hGap⟩ :=
    exists_spaced_capacity_subsum d hd E c a b 7 2 (by norm_num) w hw hTotal
  let I := (Finset.Icc (a+7) (b-7)).filter (fun j => j%2=r)
  have hI : I⊆Finset.Icc (a+7) (b-7) := Finset.filter_subset _ _
  have hx' : x∈Metric.ball c (2*dyadicRadius (b-7)) :=
    Metric.ball_subset_ball
      (mul_le_mul_of_nonneg_left (dyadicRadius_antitone (Nat.sub_le b 7)) (by norm_num)) hx
  have hBand := brownian_dyadic_source_band_crossing d hd E hE c (a+7) (b-7) I hI hGap x hx'
  have hOuter : 32*dyadicRadius (a+7) ≤ dyadicRadius a/2 := by
    dsimp only [dyadicRadius]
    rw [pow_add]
    norm_num
    nlinarith only [pow_pos (by norm_num : (0 : ℝ) < 1/2) a]
  have hEvent : {ω : ContinuousPath (Ambient d) |
      ContinuousPath.exitTime (Metric.ball c (dyadicRadius a/2)) ω < ContinuousPath.exitTime Eᶜ ω}⊆
      {ω | ContinuousPath.exitTime (Metric.ball c (32*dyadicRadius (a+7))) ω <
        ContinuousPath.exitTime Eᶜ ω} := by
    intro ω hω
    exact (path_exitTime_mono (Metric.ball_subset_ball hOuter) ω).trans_lt hω
  have hProb := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) _) (measure_mono hEvent)
  have hWeight' : (w-14*capacityWeightBound d)/2 ≤
      ∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal := by
    convert hWeight using 1 <;> norm_num
  have hArg := neg_le_neg (mul_le_mul_of_nonneg_left hWeight'
    (dyadicSourceCrossingConstant_pos d hd).le)
  exact hProb.trans (hBand.trans (Real.exp_le_exp.mpr (by
    simpa only [neg_mul] using hArg)))

end HarmonicMeasure.Heat

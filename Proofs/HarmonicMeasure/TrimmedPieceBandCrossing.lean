module

public import HarmonicMeasure.DyadicPieceBandCrossing

@[expose] public section


/-! Deleting six dyadic levels at each end and selecting one parity class
now gives the actual source-capacity crossing bound, with exact endpoint
loss12*D. The level class, all piece capacities and the stochastic crossing
law are constructed from proved results; none is a desired-bound premise. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_trimmed_piece_band_crossing (d : ℕ) (hd : 3 ≤ d)
    {J : Type*} [Fintype J] [DecidableEq J]
    (E K : Set (Ambient d)) (hE : IsCompact E) (hK : IsCompact K)
    (c : Ambient d) (a b : ℕ) (w : ℝ) (hw : 0 ≤ w)
    (hTotal : ENNReal.ofReal w ≤ ∑ j∈Finset.Icc a b,normalizedCapacityTerm d E c 1 j)
    (z : J → Ambient d) (h : NNReal) (hh : h≠0)
    (hCover : ∀ j∈Finset.Icc (a+6) (b-6),∀ x∈E∩Metric.closedBall c (dyadicRadius j),
      ∃ i : J,dist x (z i) ≤ (h : ℝ))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (f : J → (Ambient d →ᵈ Ambient d)) (hscale : ∀ i,Dilation.ratio (f i)=h/L)
    (hsep : ∀ i j,i≠j → (h : ℝ) ≤ dist (z i) (z j))
    (hImage : ∀ i,∀ x∈K,dist (f i x) (z i) ≤ (h : ℝ)/(2*(L : ℝ)))
    (β : ProbabilityMeasure (Ambient d)) (hβK : (β : Measure (Ambient d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (Ambient d)) ≤ (B : ENNReal))
    (hMesh : ∀ j∈Finset.Icc (a+6) (b-6),2*(h : ℝ) ≤ dyadicRadius j)
    (x : Ambient d) (hx : x∈Metric.ball c (dyadicRadius b)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (dyadicRadius a/2)) ω <
      ContinuousPath.exitTime (⋃ i,f i '' K)ᶜ ω}).toReal ≤
      Real.exp (-(dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
        ((w-12*capacityWeightBound d)/2)) := by
  obtain ⟨r,hr,hWeight,hGap⟩ := exists_spaced_capacity_subsum d hd E c a b 6 2 (by norm_num) w hw hTotal
  let I := (Finset.Icc (a+6) (b-6)).filter (fun j => j%2=r)
  have hI : I⊆Finset.Icc (a+6) (b-6) := Finset.filter_subset _ _
  have hx' : x∈Metric.ball c (dyadicRadius (b-6)) :=
    Metric.ball_subset_ball (dyadicRadius_antitone (Nat.sub_le b 6)) hx
  have hBand := brownian_dyadic_piece_band_crossing d hd E K hE hK c (a+6) (b-6) I hI hGap
    z h hh (fun j hj => hCover j (hI hj)) L hL f hscale hsep hImage β hβK B hβE
    (fun j hj => hMesh j (hI hj)) x hx'
  have hOuter : 32*dyadicRadius (a+6)=dyadicRadius a/2 := by
    dsimp only [dyadicRadius]
    rw [pow_add]
    norm_num
    ring
  rw [hOuter] at hBand
  have hWeight' : (w-12*capacityWeightBound d)/2 ≤
      ∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal := by
    convert hWeight using 1 <;> norm_num
  have hCoeff : 0 ≤ dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2) :=
    div_nonneg (dyadicPieceCrossingConstant_pos d hd B).le (pow_nonneg L.coe_nonneg _)
  have hProduct := mul_le_mul_of_nonneg_left hWeight' hCoeff
  apply hBand.trans
  apply Real.exp_le_exp.mpr
  simpa only [neg_div,neg_mul] using (neg_le_neg hProduct)


end HarmonicMeasure.Heat

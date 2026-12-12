module

public import HarmonicMeasure.LocalPieceCapacity
public import HarmonicMeasure.PieceBandEnergyBounds
public import HarmonicMeasure.FiniteIndexedCrossing

@[expose] public section


/-! Actual Brownian crossing of a retained dyadic capacity band for literal
local unions of existing dilation pieces. The source-to-piece capacity
bound and every stochastic recurrence are discharged by proved theorems.
Only genuine source/mesh cover and separation geometry remains explicit. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

def dyadicPieceCrossingConstant (d : ℕ) (B : NNReal) : ℝ :=
  annularSurvivalConstant d/((8 : ℝ)^(d-2)*((6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ)))

theorem dyadicPieceCrossingConstant_pos (d : ℕ) (hd : 3 ≤ d) (B : NNReal) :
    0 < dyadicPieceCrossingConstant d B := div_pos (annularSurvivalConstant_pos d hd) (by positivity)

theorem brownian_dyadic_piece_band_crossing (d : ℕ) (hd : 3 ≤ d)
    {J : Type*} [Fintype J] [DecidableEq J]
    (E K : Set (Ambient d)) (hE : IsCompact E) (hK : IsCompact K)
    (c : Ambient d) (a b : ℕ) (I : Finset ℕ) (hI : I⊆Finset.Icc a b)
    (hGap : ∀ i∈I,∀ j∈I,i < j → i+2 ≤ j)
    (z : J → Ambient d) (h : NNReal) (hh : h≠0)
    (hCover : ∀ j∈I,∀ x∈E∩Metric.closedBall c (dyadicRadius j),∃ i : J,dist x (z i) ≤ (h : ℝ))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (f : J → (Ambient d →ᵈ Ambient d)) (hscale : ∀ i,Dilation.ratio (f i)=h/L)
    (hsep : ∀ i j,i≠j → (h : ℝ) ≤ dist (z i) (z j))
    (hImage : ∀ i,∀ x∈K,dist (f i x) (z i) ≤ (h : ℝ)/(2*(L : ℝ)))
    (β : ProbabilityMeasure (Ambient d)) (hβK : (β : Measure (Ambient d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (Ambient d)) ≤ (B : ENNReal))
    (hMesh : ∀ j∈I,2*(h : ℝ) ≤ dyadicRadius j)
    (x : Ambient d) (hx : x∈Metric.ball c (dyadicRadius b)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime (Metric.ball c (32*dyadicRadius a)) ω <
      ContinuousPath.exitTime (⋃ i,f i '' K)ᶜ ω}).toReal ≤
      Real.exp (-dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2)*
        ∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) := by
  by_cases hEmpty : I=∅
  · subst I
    simpa only [Finset.sum_empty,mul_zero,Real.exp_zero,ENNReal.toReal_one] using
      ENNReal.toReal_mono (show (1 : ENNReal)≠⊤ by simp)
        ((measure_mono (μ := brownianMotionE x) (subset_univ _)).trans_eq (measure_univ (μ := brownianMotionE x)))
  have hN : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty)
  let S := ⋃ i,f i '' K
  have hS : IsCompact S := isCompact_iUnion (fun i => hK.image (Dilation.lipschitzWith (f := f i)).continuous)
  let T : ℕ → Set (Ambient d) := fun j => localPieceUnion d K z f c (dyadicRadius j) (h : ℝ)
  have hProps (j : ℕ) (hj : j∈I) := localPieceUnion_properties d hd
    (E∩Metric.closedBall c (dyadicRadius j)) K (hE.inter_right isClosed_closedBall) hK
    c (dyadicRadius j) inter_subset_right z h hh (hCover j hj) L hL f hscale hsep hImage β hβK B hβE
  have hTargets (i : Fin I.card) : T (descendingCapacityLevel I i)⊆
      Metric.closedBall c (selectedAnnularRadius I i/4) := by
    have hj := descendingCapacityLevel_mem I i
    have hBall := (hProps _ hj).2.2.1
    have hTwo : T (descendingCapacityLevel I i)⊆Metric.closedBall c (2*dyadicRadius (descendingCapacityLevel I i)) :=
      hBall.trans (Metric.closedBall_subset_closedBall (by linarith only [hMesh _ hj]))
    have heq : selectedAnnularRadius I i/4=2*dyadicRadius (descendingCapacityLevel I i) := by
      dsimp only [selectedAnnularRadius]
      ring
    rwa [heq]
  let first : Fin I.card := ⟨0,hN⟩
  let last : Fin I.card := ⟨I.card-1,by omega⟩
  have hFirst := (selectedAnnularRadius_bounds I a b hI first).1
  have hxR : x∈Metric.ball c (selectedAnnularRadius I first) :=
    Metric.ball_subset_ball ((by linarith only [dyadicRadius_pos b] : dyadicRadius b ≤ 8*dyadicRadius b).trans hFirst) hx
  have hLast := (selectedAnnularRadius_bounds I a b hI last).2
  have hOuter : 4*selectedAnnularRadius I last ≤ 32*dyadicRadius a := by linarith only [hLast]
  have hStop := brownian_finite_indexed_capacity_crossing d hd S hS.isClosed c I.card hN
    (selectedAnnularRadius I) (selectedAnnularRadius_pos I) (selectedAnnularRadius_gap I hGap)
    (fun i => T (descendingCapacityLevel I i))
    (fun i => (hProps _ (descendingCapacityLevel_mem I i)).1)
    (fun i => (hProps _ (descendingCapacityLevel_mem I i)).2.1) hTargets x hxR
  have hEvent : {ω : ContinuousPath (Ambient d) | ContinuousPath.exitTime (Metric.ball c (32*dyadicRadius a)) ω <
      ContinuousPath.exitTime Sᶜ ω}⊆
      {ω | ContinuousPath.exitTime (Metric.ball c (4*selectedAnnularRadius I last)) ω < ContinuousPath.exitTime Sᶜ ω} := by
    intro ω hω
    exact (path_exitTime_mono (Metric.ball_subset_ball hOuter) ω).trans_lt hω
  have hProbability := ENNReal.toReal_mono (measure_ne_top (brownianMotionE x) _) (measure_mono hEvent)
  have hSum := sum_selected_piece_capacity_lower d E c I T
    (fun j hj => (hProps j hj).1) B L hL (fun j hj => (hProps j hj).2.2.2)
  have hScaled := mul_le_mul_of_nonneg_left hSum (annularSurvivalConstant_pos d hd).le
  have hLreal : (0 : ℝ) < L := by
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hD : 0 < (6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ) := by positivity
  have hCoefficient : annularSurvivalConstant d*
      (1/((8 : ℝ)^(d-2)*((6 : ℝ)^(d-2)+(2 : ℝ)^(d-2)*(B : ℝ))*(L : ℝ)^(d-2)))=
      dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2) := by
    unfold dyadicPieceCrossingConstant
    field_simp
    <;> ring
  have hScaled' : (dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
      (∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) ≤
      annularSurvivalConstant d*
        (∑ i : Fin I.card,(newtonianCapacityOn d (T (descendingCapacityLevel I i))).toReal/(selectedAnnularRadius I i)^(d-2)) := by
    simpa only [←mul_assoc,hCoefficient] using hScaled
  have hExpArg : -annularSurvivalConstant d*
      (∑ i : Fin I.card,(newtonianCapacityOn d (T (descendingCapacityLevel I i))).toReal/(selectedAnnularRadius I i)^(d-2)) ≤
      -dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2)*
        (∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal) := by
    calc
      _ = -(annularSurvivalConstant d*
          (∑ i : Fin I.card,(newtonianCapacityOn d (T (descendingCapacityLevel I i))).toReal/(selectedAnnularRadius I i)^(d-2))) := by ring
      _ ≤ -((dyadicPieceCrossingConstant d B/(L : ℝ)^(d-2))*
          (∑ j∈I,(normalizedCapacityTerm d E c 1 j).toReal)) := neg_le_neg hScaled'
      _ = _ := by ring
  exact hProbability.trans (hStop.trans (Real.exp_le_exp.mpr hExpArg))

end HarmonicMeasure.Heat

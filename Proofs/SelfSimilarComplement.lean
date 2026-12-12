module

public import SelfSimilarExteriorCover
public import PositiveScaleGeometry

@[expose] public section


/-! Path connectedness of the genuine self-similar complement. A finite
same-level collection of pairwise disjoint closed word balls covers K, avoids
the two specified exterior points, and supplies a path by radial retraction. -/
noncomputable section
open Set Function Metric Filter
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Potential
variable {I : Type*} [Fintype I] [Nonempty I]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]
variable (S : SimilaritySystem I (Euclidean d))
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem joinedIn_attractor_compl_of_ball_carrier (hd : 2≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    {x y : Euclidean d} (hx : x∉S.attractor) (hy : y∉S.attractor) :
    JoinedIn S.attractorᶜ x y := by
  classical
  obtain ⟨εx,hεx,hBx⟩ := Metric.isOpen_iff.mp S.attractor_compact.isClosed.isOpen_compl x hx
  obtain ⟨εy,hεy,hBy⟩ := Metric.isOpen_iff.mp S.attractor_compact.isClosed.isOpen_compl y hy
  have hMin : 0 < min εx εy/2 := div_pos (lt_min hεx hεy) (by norm_num)
  have hpow : Tendsto (fun n : ℕ => (S.maxRatio : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) (by exact_mod_cast S.maxRatio_lt_one)
  obtain ⟨n,hn⟩ := (hpow.eventually (gt_mem_nhds hMin)).exists
  have hnx : 2*(S.maxRatio : ℝ)^n<εx := by nlinarith [min_le_left εx εy]
  have hny : 2*(S.maxRatio : ℝ)^n<εy := by nlinarith [min_le_right εx εy]
  obtain ⟨W,hLen,hCover,hDisj⟩ := S.exists_same_level_word_ball_cover hHom hB hHalf n
  obtain ⟨k,hk⟩ := S.attractor_nonempty
  have outside : ∀ (z : Euclidean d) (ε : ℝ),
      ball z ε⊆S.attractorᶜ → 2*(S.maxRatio : ℝ)^n<ε →
      z∉⋃ w : W,ball (S.wordMap w.val 0) (S.wordRatio w.val : ℝ) := by
    intro z ε hBall hSmall hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp hz
    obtain ⟨k',hk',hclose⟩ := S.word_ball_near_attractor hHalf k hk w.val hw
    rw [hLen _ w.property] at hclose
    have hb : k'∈ball z ε := by
      simpa only [mem_ball,dist_comm] using hclose.trans hSmall
    exact (hBall hb) hk'
  have hr : ∀ w : W,0<(S.wordRatio w.val : ℝ) := by
    intro w
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_pos (S.wordMap w.val)
  have hconn := HarmonicMeasure.Geometry.isPathConnected_euclidean_compl_iUnion_ball d hd
    (fun w : W => S.wordMap w.val 0) (fun w : W => (S.wordRatio w.val : ℝ)) hr hDisj
  exact (hconn.joinedIn x (outside x εx hBx hnx) y (outside y εy hBy hny)).mono
    (compl_subset_compl.mpr hCover)

theorem isPathConnected_attractor_compl_of_ball_carrier (hd : 2≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) :
    IsPathConnected S.attractorᶜ := by
  rw [isPathConnected_iff]
  refine ⟨?_,fun x hx y hy => S.joinedIn_attractor_compl_of_ball_carrier hd hHom hB hHalf hx hy⟩
  obtain ⟨z,hz⟩ := exists_norm_eq (E:=Euclidean d) (show (0 : ℝ)≤2 by norm_num)
  refine ⟨z,?_⟩
  intro hzK
  have hn : ‖z‖≤(1/2 : ℝ) := by simpa only [mem_closedBall,dist_zero_right] using hHalf hzK
  nlinarith

theorem isPathConnected_geometric_attractor_compl (hd : 2≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2))) :
    IsPathConnected S.attractorᶜ := by
  let T := HarmonicMeasure.Paper.geometricBallCarrierTwo S hInto hSep
  have hK : T.attractor=S.attractor := HarmonicMeasure.Paper.geometricBallCarrierTwo_attractor S hInto hSep hHalf
  have hHalfT : T.attractor⊆closedBall (0 : Euclidean d) (1/2) := by rwa [hK]
  have h := T.isPathConnected_attractor_compl_of_ball_carrier hd hHom
    (show ball (0 : Euclidean d) 2⊆T.carrier from ball_subset_closedBall) hHalfT
  simpa only [hK] using h

end HarmonicMeasure.SelfSimilar.SimilaritySystem

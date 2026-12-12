module

public import SelfSimilarHomotheticIsolation

@[expose] public section


/-! Literal first-generation ball geometry of the normalized system.
The closed child balls are disjoint because they lie in the actual disjoint
carrier images. The attractor is covered by strictly smaller child balls. -/
noncomputable section
open Set Metric
open HarmonicMeasure.SelfSimilar
open scoped NNReal
namespace HarmonicMeasure.Potential

theorem positiveHomothety_dist_center (d : ℕ) (c : Euclidean d) (r : NNReal) (hr : r≠0)
    (y : Euclidean d) : dist (positiveHomothety d c r hr y) c=(r : ℝ)*‖y‖ := by
  rw [dist_eq_norm,positiveHomothety_apply,show c+(r : ℝ) • y-c=(r : ℝ) • y by abel,
    norm_smul,Real.norm_of_nonneg r.coe_nonneg]

theorem positiveHomothety_image_closedBall_one (d : ℕ) (c : Euclidean d) (r : NNReal) (hr : r≠0) :
    (positiveHomothety d c r hr) '' closedBall (0 : Euclidean d) 1=closedBall c (r : ℝ) := by
  let e := positiveHomothety d c r hr
  have hrp : 0<(r : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr)
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply mem_closedBall.mpr
    rw [positiveHomothety_dist_center]
    have hn := mem_closedBall_zero_iff.mp hy
    nlinarith
  · intro hx
    refine ⟨e.symm x,?_,e.apply_symm_apply x⟩
    apply mem_closedBall_zero_iff.mpr
    have hb := mem_closedBall.mp hx
    have he := positiveHomothety_dist_center d c r hr (e.symm x)
    rw [e.apply_symm_apply x] at he
    nlinarith

variable {I : Type*} [Fintype I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

omit [NeZero d] in
theorem selfSimilar_map_closedBall_one
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y) (i : I) :
    S.maps i '' closedBall (0 : Euclidean d) 1=
      closedBall (S.maps i 0) (Dilation.ratio (S.maps i) : ℝ) := by
  have hr := Dilation.ratio_ne_zero (S.maps i)
  have he : (S.maps i : Euclidean d→Euclidean d)=
      (positiveHomothety d (S.maps i 0) (Dilation.ratio (S.maps i)) hr : Euclidean d→Euclidean d) := by
    funext y
    exact hHom i y
  calc
    _ = (positiveHomothety d (S.maps i 0) (Dilation.ratio (S.maps i)) hr) '' closedBall (0 : Euclidean d) 1 :=
      congrArg (fun f : Euclidean d→Euclidean d=>f '' closedBall (0 : Euclidean d) 1) he
    _ = _ := positiveHomothety_image_closedBall_one d _ _ hr

omit [NeZero d] in
theorem selfSimilar_child_closedBalls_disjoint
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier) :
    Pairwise (fun i j=>Disjoint (closedBall (S.maps i 0) (Dilation.ratio (S.maps i) : ℝ))
      (closedBall (S.maps j 0) (Dilation.ratio (S.maps j) : ℝ))) := by
  have hs (i : I) : closedBall (S.maps i 0) (Dilation.ratio (S.maps i) : ℝ)⊆S.maps i '' S.carrier := by
    rw [←selfSimilar_map_closedBall_one d S hHom]
    apply image_mono
    exact (closedBall_subset_ball (by norm_num : (1 : ℝ)<2)).trans hB
  intro i j hij
  exact (S.separated hij).mono (hs i) (hs j)

variable [TopologicalSpace I] [DiscreteTopology I]

theorem selfSimilar_attractor_childBall_cover
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) :
    S.attractor⊆⋃ i : I,ball (S.maps i 0) (Dilation.ratio (S.maps i) : ℝ) := by
  intro x hx
  have hu : x∈⋃ i : I,S.maps i '' S.attractor := by rwa [←S.attractor_invariant]
  obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hu
  apply mem_iUnion.mpr
  refine ⟨i,mem_ball.mpr ?_⟩
  rw [dist_eq_norm,hHom i y,show S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y-S.maps i 0=
    (Dilation.ratio (S.maps i) : ℝ) • y by abel,norm_smul,Real.norm_of_nonneg (Dilation.ratio (S.maps i)).coe_nonneg]
  have hn := mem_closedBall_zero_iff.mp (hHalf hy)
  have hrp : 0<(Dilation.ratio (S.maps i) : ℝ) := NNReal.coe_pos.mpr (Dilation.ratio_pos _)
  nlinarith

end HarmonicMeasure.Potential

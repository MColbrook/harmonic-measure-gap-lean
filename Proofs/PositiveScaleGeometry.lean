module

public import PositiveScaleCoding

@[expose] public section


/-! Literal ball geometry under the actual positive-scale conjugacy.
A common unit ball becomes the common radius-r ball; A-fold closed balls
become radius A*r balls, and separation, open containment and scalar affine
map formulas are proved. No geometry for a surrogate system is assumed. -/
noncomputable section
open Set Function Metric
open scoped NNReal ENNReal Topology Pointwise
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [Fintype I]

theorem positiveScale_image_ball (r : ℝ) (hr : 0 < r) (R : ℝ) :
    (fun x : X => r • x) '' ball (0 : X) R=ball (0 : X) (r*R) := by
  change r • ball (0 : X) R=ball (0 : X) (r*R)
  simpa only [smul_zero, Real.norm_of_nonneg hr.le] using
    (_root_.smul_ball hr.ne' (0 : X) R)

theorem positiveScale_image_closedBall (r : ℝ) (hr : 0 < r) (R : ℝ) :
    (fun x : X => r • x) '' closedBall (0 : X) R=closedBall (0 : X) (r*R) := by
  change r • closedBall (0 : X) R=closedBall (0 : X) (r*R)
  simpa only [smul_zero, Real.norm_of_nonneg hr.le] using
    (_root_.smul_closedBall' hr.ne' (0 : X) R)

theorem positiveScale_disjoint_images_iff (r : ℝ) (hr : 0 < r) (A B : Set X) :
    Disjoint ((fun x : X => r • x) '' A) ((fun x : X => r • x) '' B) ↔ Disjoint A B := by
  constructor
  · intro h
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact Set.disjoint_left.mp h ⟨x, hxA, rfl⟩ ⟨x, hxB, rfl⟩
  · intro h
    apply Set.disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have he : x=y := Dilation.injective (positiveScaleDilation r hr)
      (by simpa only [positiveScaleDilation_apply] using hxz.trans hyz.symm)
    exact Set.disjoint_left.mp h hx (he.symm ▸ hy)

theorem positiveScale_maps_closedBall_image (S : SimilaritySystem I X)
    (r : ℝ) (hr : 0 < r) (i : I) (A : ℝ) :
    (S.positiveScale r hr).maps i '' closedBall (0 : X) (A*r)=
      (fun x : X => r • x) '' (S.maps i '' closedBall (0 : X) A) := by
  rw [mul_comm A r, ← positiveScale_image_closedBall r hr A]
  exact S.positiveScale_maps_image r hr i (closedBall 0 A)

theorem positiveScale_attractor_subset_ball [CompleteSpace X] (S : SimilaritySystem I X)
    (r : ℝ) (hr : 0 < r) (R : ℝ) (hK : S.attractor⊆ball (0 : X) R) :
    (S.positiveScale r hr).attractor⊆ball (0 : X) (r*R) := by
  rw [positiveScale_attractor, ← positiveScale_image_ball r hr R]
  exact Set.image_mono hK

theorem positiveScale_normalized_geometry [CompleteSpace X] (S : SimilaritySystem I X)
    (r : ℝ) (hr : 0 < r) (A : ℝ)
    (hK : S.attractor⊆ball (0 : X) (1/2))
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : X) A) (S.maps j '' closedBall (0 : X) A)))
    (hInto : ∀ i, S.maps i '' closedBall (0 : X) A⊆ball (0 : X) 1) :
    (S.positiveScale r hr).attractor⊆ball (0 : X) (r/2) ∧
      Pairwise (fun i j => Disjoint
        ((S.positiveScale r hr).maps i '' closedBall (0 : X) (A*r))
        ((S.positiveScale r hr).maps j '' closedBall (0 : X) (A*r))) ∧
      ∀ i, (S.positiveScale r hr).maps i '' closedBall (0 : X) (A*r)⊆ball (0 : X) r := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mul_one_div] using S.positiveScale_attractor_subset_ball r hr (1/2) hK
  · intro i j hij
    rw [positiveScale_maps_closedBall_image, positiveScale_maps_closedBall_image]
    exact (positiveScale_disjoint_images_iff r hr _ _).2 (hSep hij)
  · intro i
    rw [positiveScale_maps_closedBall_image]
    have hB : ball (0 : X) r=(fun x : X => r • x) '' ball (0 : X) 1 := by
      simpa only [mul_one] using (positiveScale_image_ball (X := X) r hr 1).symm
    rw [hB]
    exact Set.image_mono (hInto i)

theorem positiveScale_maps_affine_formula (S : SimilaritySystem I X)
    (r : ℝ) (hr : 0 < r) (z : I → X) (q : I → ℝ)
    (hMaps : ∀ i x, S.maps i x=z i+q i • x) (i : I) (x : X) :
    (S.positiveScale r hr).maps i x=r • z i+q i • x := by
  rw [positiveScale_maps_apply, hMaps]
  simp only [smul_add, smul_smul]
  have he : r*(q i*r⁻¹)=q i := by field_simp [hr.ne']
  rw [he]

theorem expanded_common_closedBall_eq (A r : ℝ) (hA : 0 < A) :
    A • closedBall (0 : X) r=closedBall (0 : X) (A*r) := by
  simpa only [smul_zero, Real.norm_of_nonneg hA.le] using
    (_root_.smul_closedBall' hA.ne' (0 : X) r)

end HarmonicMeasure.SelfSimilar.SimilaritySystem

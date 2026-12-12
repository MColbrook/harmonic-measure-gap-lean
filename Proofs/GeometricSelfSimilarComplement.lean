module

public import SelfSimilarComplement

@[expose] public section


/-!
Path connectedness of the complement of a separated self-similar set. Conjugation by a positive homothety gives the result for every parent radius.
-/
noncomputable section
open Set Function Metric Filter
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.Paper
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem geometric_selfSimilar_complement_isPathConnected
    (S : SimilaritySystem I (Euclidean d)) (hd : 2≤d) (R : ℝ) (hR : 0<R)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R)))) :
    IsPathConnected S.attractorᶜ := by
  classical
  rcases isEmpty_or_nonempty I with hI|hI
  · letI : IsEmpty I := hI
    have hEmpty : S.attractor=∅ := by
      ext x
      constructor
      · rintro ⟨code,rfl⟩
        exact isEmptyElim (code 0)
      · intro hx
        exact hx.elim
    simpa only [hEmpty,compl_empty] using (isPathConnected_univ : IsPathConnected (univ : Set (Euclidean d)))
  · letI : Nonempty I := hI
    let r : ℝ := R⁻¹
    have hr : 0<r := inv_pos.mpr hR
    let T := S.positiveScale r hr
    have hClosed : closedBall (0 : Euclidean d) 2=(fun x : Euclidean d => r • x) '' closedBall 0 (2*R) := by
      rw [positiveScale_image_closedBall r hr]
      congr 1
      dsimp [r]
      field_simp [hR.ne']
    have hOpen : ball (0 : Euclidean d) 1=(fun x : Euclidean d => r • x) '' ball 0 R := by
      rw [positiveScale_image_ball r hr]
      congr 1
      exact (inv_mul_cancel₀ hR.ne').symm
    have hImage : ∀ i,T.maps i '' closedBall (0 : Euclidean d) 2=
        (fun x : Euclidean d => r • x) '' (S.maps i '' closedBall 0 (2*R)) := by
      intro i
      rw [hClosed]
      exact S.positiveScale_maps_image r hr i _
    have hIntoT : ∀ i,T.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1 := by
      intro i
      rw [hImage,hOpen]
      exact image_mono (hInto i)
    have hSepT : Pairwise (fun i j => Disjoint
        (T.maps i '' closedBall (0 : Euclidean d) 2)
        (T.maps j '' closedBall (0 : Euclidean d) 2)) := by
      intro i j hij
      rw [hImage,hImage]
      exact (positiveScale_disjoint_images_iff r hr _ _).2 (hSep hij)
    have hHalfT : T.attractor⊆closedBall (0 : Euclidean d) (1/2) := by
      change (S.positiveScale r hr).attractor⊆_
      rw [S.positiveScale_attractor]
      rintro x ⟨y,hy,rfl⟩
      have hn : ‖y‖≤R/2 := mem_closedBall_zero_iff.mp (hHalf hy)
      apply mem_closedBall_zero_iff.mpr
      calc
        ‖r • y‖=r*‖y‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
        _ ≤ r*(R/2) := mul_le_mul_of_nonneg_left hn hr.le
        _ = 1/2 := by dsimp [r];field_simp [hR.ne']
    have hHomT : ∀ i y,T.maps i y=T.maps i 0+(Dilation.ratio (T.maps i) : ℝ) • y := by
      intro i y
      have hy := S.positiveScale_maps_affine_formula r hr (fun i => S.maps i 0)
        (fun i => (Dilation.ratio (S.maps i) : ℝ)) hHom i y
      have h0 : T.maps i 0=r • S.maps i 0 := by simp only [T,positiveScale_maps_apply,smul_zero]
      calc
        T.maps i y=r • S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y := hy
        _ = T.maps i 0+(Dilation.ratio (T.maps i) : ℝ) • y := by rw [h0,S.positiveScale_ratio]
    have hConn := T.isPathConnected_geometric_attractor_compl hd hHomT hHalfT hIntoT hSepT
    have hRecover : (fun x : Euclidean d => R • x) '' T.attractorᶜ=S.attractorᶜ := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩ hx
        apply hy
        change y∈(S.positiveScale r hr).attractor
        rw [S.positiveScale_attractor]
        refine ⟨R • y,hx,?_⟩
        simp only [r,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
      · intro hx
        refine ⟨r • x,?_,?_⟩
        · intro ht
          change r • x∈(S.positiveScale r hr).attractor at ht
          rw [S.positiveScale_attractor] at ht
          obtain ⟨z,hz,hzx⟩ := ht
          have he : z=x := by
            have he' := congrArg (fun y : Euclidean d => R • y) hzx
            simpa only [smul_smul,r,mul_inv_cancel₀ hR.ne',one_smul] using he'
          exact hx (he ▸ hz)
        · simp only [smul_smul,r,mul_inv_cancel₀ hR.ne',one_smul]
    rw [←hRecover]
    have hCont : Continuous (fun x : Euclidean d => R • x) := by fun_prop
    exact hConn.image hCont

theorem geometric_selfSimilar_complement_isConnected
    (S : SimilaritySystem I (Euclidean d)) (hd : 2≤d) (R : ℝ) (hR : 0<R)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R)))) :
    IsConnected S.attractorᶜ :=
  (geometric_selfSimilar_complement_isPathConnected S hd R hR hHom hHalf hInto hSep).isConnected

end HarmonicMeasure.Paper

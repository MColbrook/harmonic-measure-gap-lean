module

public import GeometricSelfSimilarComplement
public import FiniteBallBoundedExterior

@[expose] public section


/-!
Path connectedness of the bounded complement of a separated attractor. Radial retractions around the disjoint word balls keep the connecting paths inside the larger parent ball.
-/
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

theorem wordMap_mapsTo_unit_closedBall
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (w : List I) : MapsTo (S.wordMap w) (closedBall (0 : Euclidean d) 1) (closedBall 0 1) := by
  induction w with
  | nil => exact fun _ hx => hx
  | cons i w ih =>
    intro x hx
    apply ih
    exact ball_subset_closedBall (hInto i ⟨x,closedBall_subset_closedBall (by norm_num) hx,rfl⟩)

theorem word_closedBall_subset_unitBall
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1) (w : List I) :
    closedBall (S.wordMap w 0) (S.wordRatio w : ℝ)⊆closedBall (0 : Euclidean d) 1 := by
  let r : ℝ := S.wordRatio w
  have hr : 0<r := by
    dsimp [r]
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  intro x hx
  have hx' : ‖x-S.wordMap w 0‖≤r := by simpa only [mem_closedBall,dist_eq_norm] using hx
  have hy : ‖r⁻¹ • (x-S.wordMap w 0)‖≤1 := by
    calc
      _ = r⁻¹*‖x-S.wordMap w 0‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
      _ ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have he : S.wordMap w (r⁻¹ • (x-S.wordMap w 0))=x := by
    rw [HarmonicMeasure.Annular.wordMap_homothety d S hHom w]
    change S.wordMap w 0+r • (r⁻¹ • (x-S.wordMap w 0))=x
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,add_sub_cancel]
  have h := S.wordMap_mapsTo_unit_closedBall hInto w (mem_closedBall_zero_iff.mpr hy)
  rwa [he] at h

theorem joinedIn_bounded_attractor_compl_of_ball_carrier (hd : 2≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (Rout : ℝ) (hOut : 1<Rout) {x y : Euclidean d}
    (hx : x∈ball (0 : Euclidean d) Rout \ S.attractor)
    (hy : y∈ball (0 : Euclidean d) Rout \ S.attractor) :
    JoinedIn (ball (0 : Euclidean d) Rout \ S.attractor) x y := by
  classical
  obtain ⟨εx,hεx,hBx⟩ := Metric.isOpen_iff.mp S.attractor_compact.isClosed.isOpen_compl x hx.2
  obtain ⟨εy,hεy,hBy⟩ := Metric.isOpen_iff.mp S.attractor_compact.isClosed.isOpen_compl y hy.2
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
    have hb : k'∈ball z ε := by simpa only [mem_ball,dist_comm] using hclose.trans hSmall
    exact (hBall hb) hk'
  have hr : ∀ w : W,0<(S.wordRatio w.val : ℝ) := by
    intro w
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_pos (S.wordMap w.val)
  let M : ℝ := max 1 (max ‖x‖ ‖y‖)
  have hxM : ‖x‖≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hyM : ‖y‖≤M := (le_max_right _ _).trans (le_max_right _ _)
  have h1M : 1≤M := le_max_left _ _
  have hM : M<Rout := max_lt hOut (max_lt (mem_ball_zero_iff.mp hx.1) (mem_ball_zero_iff.mp hy.1))
  let R' : ℝ := (M+Rout)/2
  have hM' : M<R' := by dsimp [R'];linarith
  have hR'Out : R'<Rout := by dsimp [R'];linarith
  have h1R' : 1<R' := h1M.trans_lt hM'
  have hR' : 0<R' := lt_trans (by norm_num) h1R'
  have hInside : ∀ w : W,closedBall (S.wordMap w.val 0) (S.wordRatio w.val : ℝ)⊆ball (0 : Euclidean d) R' := by
    intro w z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp
      (S.word_closedBall_subset_unitBall hHom hInto w.val hz)).trans_lt h1R')
  have hconn := HarmonicMeasure.Geometry.isPathConnected_euclidean_bounded_ball_exterior d hd
    (fun w : W => S.wordMap w.val 0) (fun w : W => (S.wordRatio w.val : ℝ)) hr hDisj hR' hInside
  have hxR' : x∈closedBall (0 : Euclidean d) R' := mem_closedBall_zero_iff.mpr (hxM.trans hM'.le)
  have hyR' : y∈closedBall (0 : Euclidean d) R' := mem_closedBall_zero_iff.mpr (hyM.trans hM'.le)
  apply (hconn.joinedIn x ⟨hxR',outside x εx hBx hnx⟩ y ⟨hyR',outside y εy hBy hny⟩).mono
  intro z hz
  refine ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans_lt hR'Out),?_⟩
  intro hzK
  exact hz.2 (hCover hzK)

theorem isPathConnected_bounded_attractor_compl_of_ball_carrier (hd : 2≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (Rout : ℝ) (hOut : 1<Rout) : IsPathConnected (ball (0 : Euclidean d) Rout \ S.attractor) := by
  rw [isPathConnected_iff]
  refine ⟨?_,fun x hx y hy => S.joinedIn_bounded_attractor_compl_of_ball_carrier hd hHom hB hHalf hInto Rout hOut hx hy⟩
  obtain ⟨z,hz⟩ := exists_norm_eq (E:=Euclidean d) (show (0 : ℝ)≤1 by norm_num)
  refine ⟨z,mem_ball_zero_iff.mpr (by rw [hz];exact hOut),?_⟩
  intro hzK
  have hn : ‖z‖≤(1/2 : ℝ) := mem_closedBall_zero_iff.mp (hHalf hzK)
  nlinarith

theorem isPathConnected_geometric_bounded_attractor_compl (hd : 2≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball 0 1)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) 2)
      (S.maps j '' closedBall (0 : Euclidean d) 2)))
    (Rout : ℝ) (hOut : 1<Rout) : IsPathConnected (ball (0 : Euclidean d) Rout \ S.attractor) := by
  let T := HarmonicMeasure.Paper.geometricBallCarrierTwo S hInto hSep
  have hK : T.attractor=S.attractor := HarmonicMeasure.Paper.geometricBallCarrierTwo_attractor S hInto hSep hHalf
  have hHalfT : T.attractor⊆closedBall (0 : Euclidean d) (1/2) := by rwa [hK]
  have h := T.isPathConnected_bounded_attractor_compl_of_ball_carrier hd hHom
    (show ball (0 : Euclidean d) 2⊆T.carrier from ball_subset_closedBall) hHalfT hInto Rout hOut
  simpa only [hK] using h

end HarmonicMeasure.SelfSimilar.SimilaritySystem

namespace HarmonicMeasure.Paper
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]

theorem geometric_selfSimilar_bounded_complement_isPathConnected
    (S : SimilaritySystem I (Euclidean d)) (hd : 2≤d) (R : ℝ) (hR : 0<R)
    (Rout : ℝ) (hOut : R<Rout)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R)))) :
    IsPathConnected (ball (0 : Euclidean d) Rout \ S.attractor) := by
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
    simpa only [hEmpty,sdiff_empty] using ((convex_ball (0 : Euclidean d) Rout).isPathConnected
      ⟨0,mem_ball_self (lt_trans hR hOut)⟩)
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
    have hNormOut : 1<r*Rout := by
      calc
        1=r*R := (inv_mul_cancel₀ hR.ne').symm
        _ < r*Rout := mul_lt_mul_of_pos_left hOut hr
    have hConn := T.isPathConnected_geometric_bounded_attractor_compl hd hHomT hHalfT hIntoT hSepT (r*Rout) hNormOut
    have hRecoverCompl : (fun x : Euclidean d => R • x) '' T.attractorᶜ=S.attractorᶜ := by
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
    have hBall : (fun x : Euclidean d => R • x) '' ball (0 : Euclidean d) (r*Rout)=ball 0 Rout := by
      rw [positiveScale_image_ball R hR]
      congr 1
      change R*(R⁻¹*Rout)=Rout
      rw [←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]
    have hf : Injective (fun x : Euclidean d => R • x) := by
      intro x y he
      exact Dilation.injective (f:=positiveScaleDilation R hR) (by simpa only [positiveScaleDilation_apply] using he)
    have hRecover : (fun x : Euclidean d => R • x) '' (ball (0 : Euclidean d) (r*Rout) \ T.attractor)=
        ball (0 : Euclidean d) Rout \ S.attractor := by
      change (fun x : Euclidean d => R • x) '' (ball (0 : Euclidean d) (r*Rout)∩T.attractorᶜ)=
        ball (0 : Euclidean d) Rout∩S.attractorᶜ
      rw [Set.image_inter hf,hBall,hRecoverCompl]
    rw [←hRecover]
    have hCont : Continuous (fun x : Euclidean d => R • x) := by fun_prop
    exact hConn.image hCont

theorem geometric_selfSimilar_bounded_complement_isConnected
    (S : SimilaritySystem I (Euclidean d)) (hd : 2≤d) (R : ℝ) (hR : 0<R)
    (Rout : ℝ) (hOut : R<Rout)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R)))) :
    IsConnected (ball (0 : Euclidean d) Rout \ S.attractor) :=
  (geometric_selfSimilar_bounded_complement_isPathConnected S hd R hR Rout hOut hHom hHalf hInto hSep).isConnected

theorem geometric_selfSimilar_three_halves_complement_isConnected
    (S : SimilaritySystem I (Euclidean d)) (hd : 2≤d) (R : ℝ) (hR : 0<R)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R)))) :
    IsConnected (ball (0 : Euclidean d) (3*R/2) \ S.attractor) :=
  geometric_selfSimilar_bounded_complement_isConnected S hd R hR (3*R/2) (by linarith)
    hHom hHalf hInto hSep

end HarmonicMeasure.Paper

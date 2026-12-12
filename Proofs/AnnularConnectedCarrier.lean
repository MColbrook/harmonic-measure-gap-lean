module

public import FiniteBallBoundedExterior
public import AnnularCoreGeometry

@[expose] public section


/-! A genuine fixed compact connected carrier for all annular harmonic
functions. The carrier, its connectivity and its separation from the actual
attractor are derived from normalized homothety geometry, not assumed. -/
noncomputable section
open Filter Set Metric MeasureTheory
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal NNReal ContDiff
namespace HarmonicMeasure.Geometry

theorem homothety_image_ball_eq (d : ℕ) (f : Euclidean d→Euclidean d)
    (R : ℝ) (hR : 0<R) (hHom : ∀y,f y=f 0+R•y) (a : ℝ) :
    f '' ball (0 : Euclidean d) a=ball (f 0) (R*a) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_ball,dist_eq_norm,hHom,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hR
  · intro hx
    refine ⟨R⁻¹•(x-f 0),?_,?_⟩
    · rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      have hn : ‖x-f 0‖<R*a := by simpa only [mem_ball,dist_eq_norm] using hx
      calc
        R⁻¹*‖x-f 0‖=‖x-f 0‖/R := by ring
        _ < a := (div_lt_iff₀ hR).mpr (by nlinarith only [hn])
    · rw [hHom,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
      abel

theorem homothety_image_closedBall_eq (d : ℕ) (f : Euclidean d→Euclidean d)
    (R : ℝ) (hR : 0<R) (hHom : ∀y,f y=f 0+R•y) (a : ℝ) :
    f '' closedBall (0 : Euclidean d) a=closedBall (f 0) (R*a) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_closedBall,dist_eq_norm,hHom,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hR.le
  · intro hx
    refine ⟨R⁻¹•(x-f 0),?_,?_⟩
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR)]
      have hn : ‖x-f 0‖≤R*a := by simpa only [mem_closedBall,dist_eq_norm] using hx
      calc
        R⁻¹*‖x-f 0‖=‖x-f 0‖/R := by ring
        _ ≤ a := (div_le_iff₀ hR).mpr (by nlinarith only [hn])
    · rw [hHom,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
      abel
end HarmonicMeasure.Geometry
namespace HarmonicMeasure.Annular

variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

def expandedAnnularCarrier (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d)) :
    Set (Euclidean d) := closedBall 0 (5/4)\⋃i : I,S.maps i '' ball 0 1

theorem exists_compact_connected_annular_carrier (d : ℕ) [NeZero d] (hd : 2≤d)
    (S : SimilaritySystem I (Euclidean d))
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀i,S.maps i '' closedBall (0 : Euclidean d) 2⊆ball (0 : Euclidean d) 1) :
    ∃A : Set (Euclidean d),IsCompact A ∧ IsConnected A ∧ annularCore d S⊆A ∧
      {x : Euclidean d | 1<‖x‖ ∧ ‖x‖≤5/4}⊆A ∧
      A⊆ball (0 : Euclidean d) (3/2)\S.attractor := by
  classical
  let c : I→Euclidean d := fun i=>S.maps i 0
  let r : I→ℝ := fun i=>(Dilation.ratio (S.maps i) : ℝ)
  have hr (i : I) : 0<r i := by exact_mod_cast Dilation.ratio_pos (S.maps i)
  have hOpen (i : I) : S.maps i '' ball (0 : Euclidean d) 1=ball (c i) (r i) := by
    simpa only [mul_one,c,r] using Geometry.homothety_image_ball_eq d (S.maps i) (r i) (hr i) (hHom i) 1
  have hClosed (i : I) : S.maps i '' closedBall (0 : Euclidean d) 1=closedBall (c i) (r i) := by
    simpa only [mul_one,c,r] using Geometry.homothety_image_closedBall_eq d (S.maps i) (r i) (hr i) (hHom i) 1
  have hUnion : (⋃i : I,S.maps i '' ball (0 : Euclidean d) 1)=⋃i : I,ball (c i) (r i) :=
    iUnion_congr hOpen
  have hChild (i : I) : closedBall (c i) (r i)⊆S.maps i '' S.carrier := by
    rw [←hClosed i]
    exact image_mono ((closedBall_subset_ball (by norm_num : (1 : ℝ)<2)).trans hB)
  have hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) :=
    fun _ _ hij=>(S.separated hij).mono (hChild _) (hChild _)
  have hInside (i : I) : closedBall (c i) (r i)⊆ball (0 : Euclidean d) (5/4) := by
    rw [←hClosed i]
    rintro x ⟨y,hy,rfl⟩
    apply ball_subset_ball (by norm_num : (1 : ℝ)≤5/4)
    exact hInto i ⟨y,closedBall_subset_closedBall (by norm_num : (1 : ℝ)≤2) hy,rfl⟩
  have hPath : IsPathConnected (expandedAnnularCarrier d S) := by
    unfold expandedAnnularCarrier
    rw [hUnion]
    exact Geometry.isPathConnected_euclidean_bounded_ball_exterior d hd c r hr hDisj (by norm_num) hInside
  have hCompact : IsCompact (expandedAnnularCarrier d S) := by
    unfold expandedAnnularCarrier
    exact (isCompact_closedBall (0 : Euclidean d) (5/4)).inter_right
      (isOpen_iUnion fun i=>maps_isOpenMap d S hHom i (ball 0 1) isOpen_ball).isClosed_compl
  refine ⟨expandedAnnularCarrier d S,hCompact,hPath.isConnected,?_,?_,?_⟩
  · intro x hx
    have hCore := (annularCore_compact_subset d S hHom).2.1 hx
    exact ⟨closedBall_subset_closedBall (by norm_num : (1 : ℝ)≤5/4) hCore.1,hCore.2⟩
  · rintro x ⟨hx1,hxR⟩
    refine ⟨mem_closedBall_zero_iff.mpr hxR,?_⟩
    intro hi
    obtain ⟨i,y,hy,hxy⟩ := mem_iUnion.mp hi
    have hy2 := closedBall_subset_closedBall (by norm_num : (1 : ℝ)≤2) (ball_subset_closedBall hy)
    have hxB : x∈ball (0 : Euclidean d) 1 := hInto i ⟨y,hy2,hxy⟩
    have hxlt := mem_ball_zero_iff.mp hxB
    linarith
  · intro x hx
    refine ⟨closedBall_subset_ball (by norm_num : (5/4 : ℝ)<3/2) hx.1,?_⟩
    intro hxK
    have hi : x∈⋃i : I,S.maps i '' S.attractor := by rwa [←S.attractor_invariant]
    obtain ⟨i,y,hy,hxy⟩ := mem_iUnion.mp hi
    have hyB := closedBall_subset_ball (by norm_num : (1/2 : ℝ)<1) (hHalf hy)
    exact hx.2 (mem_iUnion.mpr ⟨i,y,hyB,hxy⟩)

end HarmonicMeasure.Annular

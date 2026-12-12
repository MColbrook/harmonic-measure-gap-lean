module

public import SelfSimilarExteriorGeometry

@[expose] public section


/-! Genuine finite small-ball covers of a separated homothetic attractor.
The covers are constructed from all length-n word tuples. -/
noncomputable section
open Set Function Metric Filter
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Potential
variable {I : Type*} [Fintype I] [Nonempty I]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]
variable (S : SimilaritySystem I (Euclidean d))
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem wordMap_mapsTo_attractor (w : List I) :
    MapsTo (S.wordMap w) S.attractor S.attractor := by
  rintro z ⟨code,rfl⟩
  exact ⟨prefixWord w code,S.coding_prefixWord w code⟩

theorem word_ball_near_attractor
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (k : Euclidean d) (hk : k∈S.attractor) (w : List I)
    {x : Euclidean d} (hx : x∈ball (S.wordMap w 0) (S.wordRatio w : ℝ)) :
    ∃ z∈S.attractor,dist x z<2*(S.maxRatio : ℝ)^w.length := by
  have hr : 0<(S.wordRatio w : ℝ) := by
    rw [←S.wordMap_ratio]
    exact_mod_cast Dilation.ratio_pos (S.wordMap w)
  have hkNorm : dist (0 : Euclidean d) k≤(1/2 : ℝ) := by
    simpa only [mem_closedBall,dist_comm] using hHalf hk
  have hdist : dist (S.wordMap w 0) (S.wordMap w k)≤(S.wordRatio w : ℝ)/2 := by
    rw [Dilation.dist_eq,S.wordMap_ratio]
    nlinarith [mul_le_mul_of_nonneg_left hkNorm hr.le]
  have hratio : (S.wordRatio w : ℝ)≤(S.maxRatio : ℝ)^w.length := by
    exact_mod_cast S.wordRatio_le_max_pow w
  refine ⟨S.wordMap w k,S.wordMap_mapsTo_attractor w hk,?_⟩
  calc
    dist x (S.wordMap w k) ≤ dist x (S.wordMap w 0)+dist (S.wordMap w 0) (S.wordMap w k) := dist_triangle _ _ _
    _ < (S.wordRatio w : ℝ)+(S.wordRatio w : ℝ)/2 := add_lt_add_of_lt_of_le hx hdist
    _ ≤ 2*(S.maxRatio : ℝ)^w.length := by nlinarith

theorem exists_same_level_word_ball_cover
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2)) (n : ℕ) :
    ∃ W : Finset (List I),(∀ w∈W,w.length=n) ∧
      S.attractor⊆⋃ w : W,ball (S.wordMap w.val 0) (S.wordRatio w.val : ℝ) ∧
      Pairwise (fun u v : W => Disjoint
        (closedBall (S.wordMap u.val 0) (S.wordRatio u.val : ℝ))
        (closedBall (S.wordMap v.val 0) (S.wordRatio v.val : ℝ))) := by
  classical
  let W : Finset (List I) := Finset.univ.image (fun f : Fin n→I => List.ofFn f)
  have hLen : ∀ w∈W,w.length=n := by
    intro w hw
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hw
    exact List.length_ofFn
  refine ⟨W,hLen,?_,?_⟩
  · rintro z ⟨code,rfl⟩
    let w : List I := PiNat.res code n
    have hw : w.length=n := PiNat.res_length code n
    have hTuple : ∃ f : Fin n→I,List.ofFn f=w := by
      have aux : ∀ (v : List I) (k : ℕ),v.length=k → ∃ f : Fin k→I,List.ofFn f=v := by
        intro v k hv
        subst k
        exact ⟨v.get,List.ofFn_get v⟩
      exact aux w n hw
    obtain ⟨f,hf⟩ := hTuple
    have hwW : w∈W := Finset.mem_image.mpr ⟨f,Finset.mem_univ _,hf⟩
    refine mem_iUnion.mpr ⟨⟨w,hwW⟩,?_⟩
    have hr : 0<(S.wordRatio w : ℝ) := by
      rw [←S.wordMap_ratio]
      exact_mod_cast Dilation.ratio_pos (S.wordMap w)
    have hNorm : dist (S.coding (codeTail n code)) (0 : Euclidean d)≤(1/2 : ℝ) :=
      hHalf ⟨codeTail n code,rfl⟩
    have hCode : S.coding code=S.wordMap w (S.coding (codeTail n code)) := S.coding_eq_wordMap_tail code n
    change dist (S.coding code) (S.wordMap w 0)<(S.wordRatio w : ℝ)
    rw [hCode,Dilation.dist_eq,S.wordMap_ratio]
    nlinarith [mul_le_mul_of_nonneg_left hNorm hr.le]
  · intro u v huv
    have hne : u.val≠v.val := fun h => huv (Subtype.ext h)
    exact (S.cylinderSet_disjoint_of_length_eq (hLen _ u.property) (hLen _ v.property) hne).mono
      (S.word_closedBall_subset_cylinder hHom hB u.val)
      (S.word_closedBall_subset_cylinder hHom hB v.val)

end HarmonicMeasure.SelfSimilar.SimilaritySystem

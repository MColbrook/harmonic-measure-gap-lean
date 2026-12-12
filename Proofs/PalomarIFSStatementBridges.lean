module

public import PalomarStatementDefinitions
public import InvariantAttractorBridge

@[expose] public section

set_option backward.proofsInPublic true


/-! Equivalence of the elementary finite positive-homothety data used by the
Challenge and the actual coding systems in the proof library. The carrier is
the stated compact invariant set itself; no bound on an auxiliary carrier is
added to the mathematical hypotheses. -/
noncomputable section
open Set Metric MeasureTheory
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Approximation
open scoped NNReal ENNReal Topology
namespace PalomarHarmonic
namespace IFS
variable {d : ℕ} [NeZero d]

def nativeRatio (S : IFS d) (i : Fin S.card) : NNReal := ⟨S.ratio i,(S.ratio_pos i).le⟩

theorem nativeRatio_ne_zero (S : IFS d) (i : Fin S.card) : S.nativeRatio i≠0 := by
  intro hz
  exact (S.ratio_pos i).ne' (congrArg (fun r : NNReal => (r : ℝ)) hz)

def nativeMap (S : IFS d) (i : Fin S.card) : E d →ᵈ E d :=
  affineDilation (S.center i) (S.nativeRatio i) (S.nativeRatio_ne_zero i)

@[simp] theorem nativeMap_apply (S : IFS d) (i : Fin S.card) (x : E d) :
    S.nativeMap i x = affine S i x := rfl
@[simp] theorem nativeMap_ratio (S : IFS d) (i : Fin S.card) :
    (Dilation.ratio (S.nativeMap i) : ℝ) = S.ratio i := by
  exact congrArg (fun r : NNReal => (r : ℝ))
    (affineDilation_ratio (S.center i) (S.nativeRatio i) (S.nativeRatio_ne_zero i))

def toNative (S : IFS d) (R A : ℝ) (hA : 2≤A) (hg : Geometry S R A) :
    SimilaritySystem (Fin S.card) (E d) where
  maps := S.nativeMap
  carrier := S.K
  compact := S.compact
  nonempty := S.nonempty
  into i x hx := by
    rw [S.invariant]
    exact mem_iUnion.mpr ⟨i,x,hx,rfl⟩
  contracting i := by
    apply NNReal.coe_lt_coe.mp
    simpa only [nativeMap_ratio, NNReal.coe_one] using S.ratio_lt_one i
  separated := by
    have hKR : S.K⊆closedBall (0 : E d) (A*R) :=
      hg.2.1.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by nlinarith [hg.1])))
    intro i j hij
    exact (hg.2.2.2 hij).mono (image_mono hKR) (image_mono hKR)

theorem toNative_attractor (S : IFS d) (R A : ℝ) (hA : 2≤A) (hg : Geometry S R A) :
    (S.toNative R A hA hg).attractor = S.K := by
  apply SimilaritySystem.attractor_eq_carrier_of_cover
  intro x hx
  obtain ⟨i,y,hy,heq⟩ := mem_iUnion.mp (S.invariant.le hx)
  exact mem_iUnion.mpr ⟨i,y,hy,heq⟩

theorem toNative_homotheties (S : IFS d) (R A : ℝ) (hA : 2≤A) (hg : Geometry S R A) :
    ∀ i x,(S.toNative R A hA hg).maps i x =
      (S.toNative R A hA hg).maps i 0+
        (Dilation.ratio ((S.toNative R A hA hg).maps i) : ℝ) • x := by
  intro i x
  change S.nativeMap i x=S.nativeMap i 0+(Dilation.ratio (S.nativeMap i) : ℝ) • x
  simp [affine]

theorem toNative_wordMap (S : IFS d) (R A : ℝ) (hA : 2≤A) (hg : Geometry S R A)
    (w : List (Fin S.card)) (x : E d) :
    (S.toNative R A hA hg).wordMap w x=wordMap S w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (affine S i x)

theorem toNative_wordRatio (S : IFS d) (R A : ℝ) (hA : 2≤A) (hg : Geometry S R A)
    (w : List (Fin S.card)) :
    ((S.toNative R A hA hg).wordRatio w : ℝ)=wordRatio S w := by
  induction w with
  | nil => simp [SimilaritySystem.wordRatio, wordRatio]
  | cons i w ih =>
    simp only [SimilaritySystem.wordRatio, wordRatio, List.map_cons, List.prod_cons,
      NNReal.coe_mul]
    change (Dilation.ratio (S.nativeMap i) : ℝ)*
      ((S.toNative R A hA hg).wordRatio w : ℝ)=S.ratio i*wordRatio S w
    rw [nativeMap_ratio, ih]

def ofNative {N : ℕ} (T : SimilaritySystem (Fin N) (E d))
    (hHom : ∀ i x,T.maps i x=T.maps i 0+(Dilation.ratio (T.maps i) : ℝ) • x)
    (hne : T.attractor.Nonempty) : IFS d where
  card := N
  center i := T.maps i 0
  ratio i := Dilation.ratio (T.maps i)
  ratio_pos i := by exact_mod_cast Dilation.ratio_pos (T.maps i)
  ratio_lt_one i := by exact_mod_cast T.contracting i
  K := T.attractor
  compact := T.attractor_compact
  nonempty := hne
  invariant := by simpa only [←hHom] using T.attractor_invariant

@[simp] theorem ofNative_affine {N : ℕ} (T : SimilaritySystem (Fin N) (E d))
    (hHom : ∀ i x,T.maps i x=T.maps i 0+(Dilation.ratio (T.maps i) : ℝ) • x)
    (hne : T.attractor.Nonempty) (i : Fin N) (x : E d) :
    affine (ofNative T hHom hne) i x=T.maps i x :=
  (hHom i x).symm

theorem ofNative_geometry {N : ℕ} (T : SimilaritySystem (Fin N) (E d))
    (hHom : ∀ i x,T.maps i x=T.maps i 0+(Dilation.ratio (T.maps i) : ℝ) • x)
    (hne : T.attractor.Nonempty) (R A : ℝ) (hR : 0<R)
    (hHalf : T.attractor⊆ball (0 : E d) (R/2))
    (hInto : ∀ i,T.maps i '' closedBall (0 : E d) (A*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (T.maps i '' closedBall (0 : E d) (A*R))
      (T.maps j '' closedBall (0 : E d) (A*R)))) :
    Geometry (ofNative T hHom hne) R A := by
  refine ⟨hR,hHalf,?_,?_⟩
  · intro i
    simpa only [show affine (ofNative T hHom hne) i = T.maps i from funext (ofNative_affine T hHom hne i)] using hInto i
  · intro i j hij
    simpa only [show affine (ofNative T hHom hne) i = T.maps i from funext (ofNative_affine T hHom hne i),
      show affine (ofNative T hHom hne) j = T.maps j from funext (ofNative_affine T hHom hne j)] using hSep hij

end IFS
end PalomarHarmonic

module

public import PalomarIFSStatementBridges
public import PalomarAnalyticStatementBridges

@[expose] public section

set_option backward.proofsInPublic true


/-! Reconstruct the genuine closed radius-two coding carrier from the literal
ball separation hypotheses. The physical maps and invariant attractor are
preserved, so no auxiliary carrier condition narrows the paper's class. -/
noncomputable section
open Set Metric MeasureTheory
open HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology
namespace PalomarHarmonic.IFS
variable {d : ℕ} [NeZero d]

theorem toNative_into_two (S : IFS d) (hg : Geometry S 1 2) :
    ∀ i,(S.toNative 1 2 le_rfl hg).maps i '' closedBall (0 : E d) 2 ⊆ ball 0 1 := by
  change ∀ i,affine S i '' closedBall (0 : E d) 2 ⊆ ball 0 1
  simpa only [mul_one] using hg.2.2.1

theorem toNative_separated_two (S : IFS d) (hg : Geometry S 1 2) :
    Pairwise (fun i j => Disjoint
      ((S.toNative 1 2 le_rfl hg).maps i '' closedBall (0 : E d) 2)
      ((S.toNative 1 2 le_rfl hg).maps j '' closedBall (0 : E d) 2)) := by
  change Pairwise (fun i j => Disjoint
    (affine S i '' closedBall (0 : E d) 2)
    (affine S j '' closedBall (0 : E d) 2))
  simpa only [mul_one] using hg.2.2.2

theorem toNative_half (S : IFS d) (hg : Geometry S 1 2) :
    (S.toNative 1 2 le_rfl hg).attractor ⊆ closedBall (0 : E d) (1/2) := by
  rw [toNative_attractor]
  exact hg.2.1.trans ball_subset_closedBall

def ballNative (S : IFS d) (hg : Geometry S 1 2) :
    SimilaritySystem (Fin S.card) (E d) :=
  HarmonicMeasure.Paper.geometricBallCarrierTwo (S.toNative 1 2 le_rfl hg)
    (S.toNative_into_two hg) (S.toNative_separated_two hg)

@[simp] theorem ballNative_attractor (S : IFS d) (hg : Geometry S 1 2) :
    (S.ballNative hg).attractor = S.K :=
  (HarmonicMeasure.Paper.geometricBallCarrierTwo_attractor
    (S.toNative 1 2 le_rfl hg) (S.toNative_into_two hg)
    (S.toNative_separated_two hg) (S.toNative_half hg)).trans
      (S.toNative_attractor 1 2 le_rfl hg)

@[simp] theorem ballNative_maps (S : IFS d) (hg : Geometry S 1 2)
    (i : Fin S.card) (x : E d) : (S.ballNative hg).maps i x = affine S i x := rfl

theorem ballNative_homotheties (S : IFS d) (hg : Geometry S 1 2) :
    ∀ i x,(S.ballNative hg).maps i x = (S.ballNative hg).maps i 0 +
      (Dilation.ratio ((S.ballNative hg).maps i) : ℝ) • x :=
  S.toNative_homotheties 1 2 le_rfl hg

theorem ballNative_contains_ball_two (S : IFS d) (hg : Geometry S 1 2) :
    ball (0 : E d) 2 ⊆ (S.ballNative hg).carrier := ball_subset_closedBall

theorem ballNative_half (S : IFS d) (hg : Geometry S 1 2) :
    (S.ballNative hg).attractor ⊆ closedBall (0 : E d) (1/2) := by
  rw [ballNative_attractor]
  exact hg.2.1.trans ball_subset_closedBall

theorem ballNative_into_two (S : IFS d) (hg : Geometry S 1 2) :
    ∀ i,(S.ballNative hg).maps i '' closedBall (0 : E d) 2 ⊆ ball 0 1 :=
  S.toNative_into_two hg

@[simp] theorem ballNative_wordMap (S : IFS d) (hg : Geometry S 1 2)
    (w : List (Fin S.card)) (x : E d) :
    (S.ballNative hg).wordMap w x = wordMap S w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih => exact ih (affine S i x)

@[simp] theorem ballNative_wordRatio (S : IFS d) (hg : Geometry S 1 2)
    (w : List (Fin S.card)) :
    ((S.ballNative hg).wordRatio w : ℝ) = wordRatio S w :=
  S.toNative_wordRatio 1 2 le_rfl hg w

theorem alphabet_nonempty (S : IFS d) : Nonempty (Fin S.card) := by
  obtain ⟨x, hx⟩ := S.nonempty
  obtain ⟨i, _hi⟩ := mem_iUnion.mp (S.invariant.le hx)
  exact ⟨i⟩

end PalomarHarmonic.IFS

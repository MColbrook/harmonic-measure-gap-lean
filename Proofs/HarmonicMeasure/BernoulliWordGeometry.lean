module

public import HarmonicMeasure.BernoulliPrefix
public import HarmonicMeasure.SelfSimilarCylinders
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


/-! Literal finite forward blocks versus the existing reversed-list Dilation
composition. Prefix insertion is identified with the actual geometric map;
variable ratio products and actual Bernoulli cylinder masses are preserved. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def wordOfBlock {n : ℕ} (w : Fin n → I) : List I := (List.ofFn w).reverse

theorem wordOfBlock_length {n : ℕ} (w : Fin n → I) : (wordOfBlock w).length=n := by
  simp [wordOfBlock]

theorem res_eq_wordOfBlock_future (x : ℕ → I) (n : ℕ) :
    PiNat.res x n=wordOfBlock (futureBlock n x) := by
  induction n with
  | zero => simp [wordOfBlock]
  | succ n ih =>
    change x n::PiNat.res x n=(List.ofFn (fun k : Fin (n+1) => x k)).reverse
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_concat,ih]
    rfl

theorem res_eq_wordOfBlock_iff {n : ℕ} (x : ℕ → I) (w : Fin n → I) :
    PiNat.res x n=wordOfBlock w ↔ futureBlock n x=w := by
  rw [res_eq_wordOfBlock_future]
  constructor
  · intro h
    exact List.ofFn_injective (List.reverse_injective h)
  · intro h
    rw [h]

theorem res_prefixConcat_wordOfBlock {n : ℕ} (w : Fin n → I) (x : ℕ → I) :
    PiNat.res (prefixConcat w x) n=wordOfBlock w :=
  (res_eq_wordOfBlock_iff _ _).mpr (futureBlock_prefixConcat w x)

end HarmonicMeasure.Symbolic
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
open HarmonicMeasure.Symbolic
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X] [CompleteSpace X]
variable [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
variable [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem coding_prefixConcat {n : ℕ} (w : Fin n → I) (x : ℕ → I) :
    S.coding (prefixConcat w x)=S.wordMap (wordOfBlock w) (S.coding x) := by
  have ht : codeTail n (prefixConcat w x)=x := by
    funext k
    have hk : ¬n+k<n := by omega
    simp [codeTail,prefixConcat,hk]
  have h := S.coding_eq_wordMap_tail (prefixConcat w x) n
  rw [res_prefixConcat_wordOfBlock,ht] at h
  exact h

theorem wordRatio_wordOfBlock {n : ℕ} (w : Fin n → I) :
    S.wordRatio (wordOfBlock w)=∏ j,Dilation.ratio (S.maps (w j)) := by
  simp [wordRatio,wordOfBlock,List.map_reverse,List.prod_reverse,List.map_ofFn,List.prod_ofFn]

theorem bernoulli_cylinder_mass (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    S.codedMeasure (bernoulliSequence p) (S.attractorCylinder (wordOfBlock w))=
      ∏ j,p {w j} := by
  have hset : {x : ℕ → I | PiNat.res x (wordOfBlock w).length=wordOfBlock w}=
      futureCylinder w := by
    rw [wordOfBlock_length]
    ext x
    exact (res_eq_wordOfBlock_iff x w).trans (funext_iff)
  rw [S.codedMeasure_attractorCylinder,hset,bernoulli_futureCylinder]

end HarmonicMeasure.SelfSimilar.SimilaritySystem

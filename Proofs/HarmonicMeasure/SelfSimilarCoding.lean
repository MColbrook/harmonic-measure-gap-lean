module

public import Mathlib.Topology.MetricSpace.CantorScheme
public import Mathlib.Topology.MetricSpace.Dilation
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section


/-!
# Coding genuine finite variable-ratio similarity systems

The maps are Mathlib Dilation maps, not an assumed coding map. This component
reuses Hanting Zhang's dilation theory and Felix Weilacher's CantorScheme
intersection/continuity/injectivity theorems from the exact pinned Mathlib.

PiNat.res stores finite prefixes as reversed lists. wordMap follows that
convention, so the first digit remains the outermost similarity. The proved
coding_prepend and attractor_invariant equations expose this orientation.
The coded measure is an actual pushforward and its cylinder formula is exact.
No entropy limit or exact-dimensionality conclusion is asserted here.
-/
noncomputable section
open Set Function Filter Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.SelfSimilar
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X]

/-- Genuine finite contracting similarities preserving a compact carrier.
Separation refers to their actual first-generation images. -/
structure SimilaritySystem (I X : Type*) [Fintype I] [MetricSpace X] where
  maps : I → X →ᵈ X
  carrier : Set X
  compact : IsCompact carrier
  nonempty : carrier.Nonempty
  into : ∀ i, MapsTo (maps i) carrier carrier
  contracting : ∀ i, Dilation.ratio (maps i) < 1
  separated : Pairwise (fun i j => Disjoint ((maps i) '' carrier) ((maps j) '' carrier))

namespace SimilaritySystem

variable (S : SimilaritySystem I X)

def wordMap : List I → X →ᵈ X
  | [] => Dilation.id X
  | i :: w => (wordMap w).comp (S.maps i)

def wordRatio (w : List I) : ℝ≥0 := (w.map (fun i => Dilation.ratio (S.maps i))).prod

def cylinderSet (w : List I) : Set X := S.wordMap w '' S.carrier

def maxRatio : ℝ≥0 := Finset.univ.sup (fun i => Dilation.ratio (S.maps i))

theorem ratio_le_max (i : I) : Dilation.ratio (S.maps i) ≤ S.maxRatio :=
  Finset.le_sup (f := fun i => Dilation.ratio (S.maps i)) (Finset.mem_univ i)

theorem maxRatio_lt_one : S.maxRatio < 1 :=
  (Finset.sup_lt_iff (by norm_num : (0 : ℝ≥0) < 1)).mpr (fun i _ => S.contracting i)

theorem wordMap_ratio (w : List I) : Dilation.ratio (S.wordMap w) = S.wordRatio w := by
  induction w with
  | nil => simpa only [wordMap, wordRatio, List.map_nil, List.prod_nil] using (Dilation.ratio_id (α := X))
  | cons i w ih =>
    rw [wordMap, Dilation.ratio_comp, ih]
    simp [wordRatio, mul_comm]

theorem wordRatio_le_max_pow (w : List I) : S.wordRatio w ≤ S.maxRatio ^ w.length := by
  induction w with
  | nil => simp [wordRatio]
  | cons i w ih =>
    simp only [wordRatio, List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    calc
      Dilation.ratio (S.maps i) * (List.map (fun j => Dilation.ratio (S.maps j)) w).prod
          ≤ S.maxRatio * S.maxRatio ^ w.length := mul_le_mul' (S.ratio_le_max i) ih
      _ = S.maxRatio ^ w.length * S.maxRatio := mul_comm _ _

theorem wordMap_into (w : List I) : MapsTo (S.wordMap w) S.carrier S.carrier := by
  induction w with
  | nil => intro x hx; exact hx
  | cons i w ih => intro x hx; exact ih (S.into i hx)

theorem cylinderSet_nonempty (w : List I) : (S.cylinderSet w).Nonempty :=
  S.nonempty.image (S.wordMap w)

theorem cylinderSet_compact (w : List I) : IsCompact (S.cylinderSet w) :=
  S.compact.image (Dilation.lipschitzWith (f := S.wordMap w)).continuous

theorem cylinderSet_antitone : CantorScheme.Antitone S.cylinderSet := by
  intro w i
  rintro x ⟨y, hy, rfl⟩
  exact ⟨S.maps i y, S.into i hy, rfl⟩

theorem cylinderSet_closureAntitone : CantorScheme.ClosureAntitone S.cylinderSet :=
  S.cylinderSet_antitone.closureAntitone (fun w => (S.cylinderSet_compact w).isClosed)

theorem cylinderSet_disjoint : CantorScheme.Disjoint S.cylinderSet := by
  intro w i j hij
  rw [Set.disjoint_left]
  rintro x ⟨u, hu, hux⟩ ⟨v, hv, hvx⟩
  have heq : S.maps i u = S.maps j v :=
    Dilation.injective (f := S.wordMap w) (hux.trans hvx.symm)
  exact Set.disjoint_left.mp (S.separated hij) ⟨u, hu, rfl⟩ ⟨v, hv, heq.symm⟩

theorem cylinderSet_ediam (w : List I) :
    Metric.ediam (S.cylinderSet w) = (S.wordRatio w : ℝ≥0∞) * Metric.ediam S.carrier := by
  rw [cylinderSet, Dilation.ediam_image, S.wordMap_ratio]

theorem cylinderSet_vanishingDiam : CantorScheme.VanishingDiam S.cylinderSet := by
  intro x
  have hq : (S.maxRatio : ℝ≥0∞) < 1 := by exact_mod_cast S.maxRatio_lt_one
  have hdiam : Metric.ediam S.carrier ≠ ∞ :=
    Metric.isBounded_iff_ediam_ne_top.mp S.compact.isBounded
  have hlim := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq) (Or.inr hdiam)
  have hlim' : Tendsto (fun n : ℕ => (S.maxRatio : ℝ≥0∞)^n * Metric.ediam S.carrier)
      atTop (𝓝 0) := by simpa only [zero_mul] using hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
  · intro n; exact bot_le
  · intro n
    change Metric.ediam (S.cylinderSet (PiNat.res x n)) ≤
      (S.maxRatio : ℝ≥0∞)^n * Metric.ediam S.carrier
    rw [S.cylinderSet_ediam]
    have hb := S.wordRatio_le_max_pow (PiNat.res x n)
    have hb0 : S.wordRatio (PiNat.res x n) ≤ S.maxRatio^n := by
      simpa only [PiNat.res_length] using hb
    have hb' : (S.wordRatio (PiNat.res x n) : ℝ≥0∞) ≤ (S.maxRatio : ℝ≥0∞)^n := by
      exact_mod_cast hb0
    exact mul_le_mul' hb' le_rfl


variable [CompleteSpace X]

theorem coding_domain : (CantorScheme.inducedMap S.cylinderSet).1 = Set.univ :=
  S.cylinderSet_closureAntitone.map_of_vanishingDiam S.cylinderSet_vanishingDiam
    S.cylinderSet_nonempty

/-- The actual unique point in the nested similarity cylinders of an infinite code. -/
def coding (x : ℕ → I) : X :=
  (CantorScheme.inducedMap S.cylinderSet).2
    ⟨x, by rw [S.coding_domain]; exact Set.mem_univ _⟩

theorem coding_mem (x : ℕ → I) (n : ℕ) :
    S.coding x ∈ S.cylinderSet (PiNat.res x n) :=
  CantorScheme.map_mem _ n

theorem coding_mem_carrier (x : ℕ → I) : S.coding x ∈ S.carrier := by
  have h := S.coding_mem x 0
  simpa only [PiNat.res_zero, cylinderSet, wordMap, Dilation.coe_id,
    Set.image_id] using h

theorem coding_injective : Function.Injective S.coding := by
  intro x y h
  have h' : (⟨x, by rw [S.coding_domain]; exact Set.mem_univ _⟩ :
      (CantorScheme.inducedMap S.cylinderSet).1) =
      ⟨y, by rw [S.coding_domain]; exact Set.mem_univ _⟩ :=
    S.cylinderSet_disjoint.map_injective h
  exact congrArg Subtype.val h'


/-- Separation makes membership in a physical cylinder equivalent to the
literal finite prefix of the actual code. -/
theorem coding_mem_cylinder_iff (x : ℕ → I) (w : List I) :
    S.coding x ∈ S.cylinderSet w ↔ PiNat.res x w.length = w := by
  constructor
  · intro hx
    induction w with
    | nil => simp
    | cons i w ih =>
      have hp : S.coding x ∈ S.cylinderSet w := S.cylinderSet_antitone w i hx
      have hw : PiNat.res x w.length = w := ih hp
      have hnext := S.coding_mem x (w.length+1)
      rw [PiNat.res_succ, hw] at hnext
      have hdigit : x w.length = i := by
        by_contra hn
        exact Set.disjoint_left.mp (S.cylinderSet_disjoint w hn) hnext hx
      simpa only [List.length_cons, PiNat.res_succ, hw, hdigit]
  · intro h
    rw [← h]
    exact S.coding_mem x w.length

/-- A point lying in every nested physical cylinder is the coding limit. -/
theorem coding_unique (x : ℕ → I) {y : X}
    (hy : ∀ n : ℕ, y ∈ S.cylinderSet (PiNat.res x n)) : y = S.coding x := by
  apply edist_eq_zero.mp
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (S.cylinderSet_vanishingDiam x)
  exact Filter.Eventually.of_forall (fun n => Metric.edist_le_ediam_of_mem (hy n) (S.coding_mem x n))


/-- Prefix one symbol in the literal infinite coding sequence. -/
def prepend (i : I) (x : ℕ → I) : ℕ → I
  | 0 => i
  | n+1 => x n

theorem res_prepend (i : I) (x : ℕ → I) (n : ℕ) :
    PiNat.res (prepend i x) (n+1) = PiNat.res x n ++ [i] := by
  induction n with
  | zero => simp [PiNat.res, prepend]
  | succ n ih =>
    change x n :: PiNat.res (prepend i x) (n+1) =
      (x n :: PiNat.res x n) ++ [i]
    rw [ih]
    rfl

theorem wordMap_append (u v : List I) :
    S.wordMap (u ++ v) = (S.wordMap v).comp (S.wordMap u) := by
  induction u with
  | nil => simp only [List.nil_append, wordMap, Dilation.comp_id]
  | cons i u ih => simp only [List.cons_append, wordMap, ih, Dilation.comp_assoc]

theorem cylinderSet_append (u v : List I) :
    S.cylinderSet (u ++ v) = S.wordMap v '' S.cylinderSet u := by
  rw [cylinderSet, S.wordMap_append]
  exact (Set.image_image (S.wordMap v) (S.wordMap u) S.carrier).symm

theorem coding_prepend (i : I) (x : ℕ → I) :
    S.coding (prepend i x) = S.maps i (S.coding x) := by
  symm
  apply S.coding_unique (prepend i x)
  intro n
  cases n with
  | zero =>
    simpa only [PiNat.res_zero, cylinderSet, wordMap, Dilation.coe_id, Set.image_id]
      using S.into i (S.coding_mem_carrier x)
  | succ n =>
    rw [res_prepend, S.cylinderSet_append]
    change S.maps i (S.coding x) ∈ S.maps i '' S.cylinderSet (PiNat.res x n)
    exact ⟨S.coding x, S.coding_mem x n, rfl⟩

variable [TopologicalSpace I] [DiscreteTopology I]

theorem coding_continuous : Continuous S.coding := by
  have hcont : Continuous (fun x : ℕ → I =>
      (⟨x, by rw [S.coding_domain]; exact Set.mem_univ _⟩ :
        (CantorScheme.inducedMap S.cylinderSet).1)) :=
    by fun_prop
  exact S.cylinderSet_vanishingDiam.map_continuous.comp hcont

/-- The genuine compact self-similar set, as the range of actual coding. -/
def attractor : Set X := Set.range S.coding

theorem attractor_compact : IsCompact S.attractor :=
  isCompact_range S.coding_continuous


/-- A nonempty alphabet gives an actual point of the compact attractor. -/
theorem attractor_nonempty [Nonempty I] : S.attractor.Nonempty := by
  let x : ℕ → I := fun _ => Classical.choice (inferInstance : Nonempty I)
  exact ⟨S.coding x, x, rfl⟩

/-- The compact coding range satisfies the genuine self-similar set equation. -/
theorem attractor_invariant : S.attractor = ⋃ i : I, S.maps i '' S.attractor := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    let tail : ℕ → I := fun n => x (n+1)
    have hx : x = prepend (x 0) tail := by
      funext n
      cases n <;> rfl
    have heq : S.coding x = S.maps (x 0) (S.coding tail) := by
      conv_lhs => rw [hx, S.coding_prepend]
    exact mem_iUnion.mpr ⟨x 0, S.coding tail, ⟨tail, rfl⟩, heq.symm⟩
  · intro hy
    obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.mp hy
    obtain ⟨x, rfl⟩ := hz
    exact ⟨prepend i x, (S.coding_prepend i x).trans hzy⟩


variable [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]

/-- The actual spatial measure carried by the coding of a symbolic measure. -/
def codedMeasure (ν : MeasureTheory.Measure (ℕ → I)) : MeasureTheory.Measure X :=
  MeasureTheory.Measure.map S.coding ν

theorem codedMeasure_cylinder (ν : MeasureTheory.Measure (ℕ → I)) (w : List I) :
    S.codedMeasure ν (S.cylinderSet w) = ν {x | PiNat.res x w.length = w} := by
  rw [codedMeasure, MeasureTheory.Measure.map_apply S.coding_continuous.measurable
    (S.cylinderSet_compact w).isClosed.measurableSet]
  congr 1
  ext x
  simp only [Set.mem_preimage, S.coding_mem_cylinder_iff, Set.mem_ofPred_eq]

theorem codedMeasure_carried_by_attractor (ν : MeasureTheory.Measure (ℕ → I)) :
    S.codedMeasure ν S.attractorᶜ = 0 := by
  rw [codedMeasure, MeasureTheory.Measure.map_apply S.coding_continuous.measurable
    S.attractor_compact.isClosed.measurableSet.compl]
  have hpre : S.coding ⁻¹' S.attractorᶜ = ∅ := by
    ext x
    simp [attractor]
  rw [hpre, MeasureTheory.measure_empty]

instance codedMeasure_isProbability (ν : MeasureTheory.Measure (ℕ → I))
    [MeasureTheory.IsProbabilityMeasure ν] : MeasureTheory.IsProbabilityMeasure (S.codedMeasure ν) := by
  constructor
  rw [codedMeasure, MeasureTheory.Measure.map_apply S.coding_continuous.measurable
    MeasurableSet.univ]
  simp

end SimilaritySystem
end HarmonicMeasure.SelfSimilar



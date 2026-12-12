module

public import HarmonicMeasure.AlgebraMeasureComparison

@[expose] public section


/-!
# Actual finite-prefix algebra and extension of cylinder comparisons

The generating-algebra construction follows the attributed finite-window
construction in GibbsUniqueness.lean at upstream revision
2f3f2589cf364811ba240b2195a583cd2228f870 (Apache-2.0), specialized to genuine
one-sided prefixes. No stationarity assumption is needed on either measure.
-/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal symmDiff
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def restrictPrefix {m n : ℕ} (h : m≤n) (w : Fin n → I) : Fin m → I :=
  fun k => w ⟨k,k.isLt.trans_le h⟩

theorem restrictPrefix_futureBlock {m n : ℕ} (h : m≤n) (x : ℕ → I) :
    restrictPrefix h (futureBlock n x)=futureBlock m x := by rfl

def prefixSets (I : Type*) : Set (Set (ℕ → I)) :=
  {A | ∃ (n : ℕ) (F : Set (Fin n → I)), A=futureBlock n ⁻¹' F}

theorem prefix_preimage_eq_of_le {m n : ℕ} (h : m≤n) (F : Set (Fin m → I)) :
    futureBlock m ⁻¹' F = futureBlock n ⁻¹' (restrictPrefix h ⁻¹' F) := by
  ext x
  simp only [mem_preimage,restrictPrefix_futureBlock]

theorem isSetAlgebra_prefixSets : IsSetAlgebra (prefixSets I) where
  empty_mem := ⟨0,∅,rfl⟩
  compl_mem := by
    rintro _ ⟨n,F,rfl⟩
    exact ⟨n,Fᶜ,rfl⟩
  union_mem := by
    rintro _ _ ⟨m,F,rfl⟩ ⟨n,G,rfl⟩
    refine ⟨max m n, restrictPrefix (le_max_left m n) ⁻¹' F ∪
      restrictPrefix (le_max_right m n) ⁻¹' G, ?_⟩
    rw [preimage_union,← prefix_preimage_eq_of_le,← prefix_preimage_eq_of_le]

theorem measurable_futureBlock (n : ℕ) : Measurable (futureBlock (I := I) n) :=
  Measurable.of_eval fun k => measurable_pi_apply (k : ℕ)

theorem generateFrom_prefixSets :
    MeasurableSpace.generateFrom (prefixSets I)=(inferInstance : MeasurableSpace (ℕ → I)) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨n,F,rfl⟩
    exact measurable_futureBlock n (Set.to_countable F).measurableSet
  · refine iSup_le fun k => ?_
    rintro _ ⟨T,hT,rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨k+1,{w | w ⟨k,Nat.lt_succ_self k⟩∈T}, ?_⟩
    ext x
    rfl

theorem futureCylinder_eq_preimage {n : ℕ} (w : Fin n → I) :
    futureCylinder w=futureBlock n ⁻¹' {w} := by
  ext x
  simp only [futureCylinder,mem_ofPred_eq,mem_preimage,mem_singleton_iff,funext_iff,futureBlock]

theorem measure_futureBlock_preimage (ν : Measure (ℕ → I)) (n : ℕ)
    (F : Finset (Fin n → I)) :
    ν (futureBlock n ⁻¹' (F : Set (Fin n → I)))=∑ w∈F,ν (futureCylinder w) := by
  rw [← sum_measure_preimage_singleton F fun w _ =>
    measurable_futureBlock n (measurableSet_singleton w)]
  exact Finset.sum_congr rfl fun w _ => by rw [futureCylinder_eq_preimage]

/-- Genuine finite measures compared on all prefix cylinders are compared on every Borel set. -/
theorem le_of_futureCylinder_le {ν κ : Measure (ℕ → I)} [IsFiniteMeasure ν] [IsFiniteMeasure κ]
    {K : ℝ≥0∞} (hK : K≠∞)
    (hbound : ∀ (n : ℕ) (w : Fin n → I), κ (futureCylinder w)≤K*ν (futureCylinder w)) :
    κ≤K • ν := by
  classical
  apply measure_le_of_generating_algebra (prefixSets I) isSetAlgebra_prefixSets
    generateFrom_prefixSets hK
  rintro _ ⟨n,F,rfl⟩
  have hF : (F : Set (Fin n → I))=((F.toFinset : Finset _) : Set _) := by simp
  rw [hF,measure_futureBlock_preimage κ n,measure_futureBlock_preimage ν n,Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => hbound n w

end HarmonicMeasure.Symbolic

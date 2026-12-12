module

public import HarmonicMeasure.BernoulliPairs

@[expose] public section


/-! Actual independent-pair first-differing-digit partition. A zero diagonal
implies a literal countable measure and nonnegative-integral decomposition. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def pairFirstDifference (n : ℕ) : Set ((ℕ → I)×(ℕ → I)) :=
  pairCommonPrefix n∩{z | z.1 n≠z.2 n}

theorem mem_pairCommonPrefix_iff (z : (ℕ → I)×(ℕ → I)) (n : ℕ) :
    z∈pairCommonPrefix n ↔ ∀ k<n,z.1 k=z.2 k := by
  constructor
  · intro h k hk
    exact congrFun h ⟨k,hk⟩
  · intro h
    apply funext
    intro k
    exact h k k.isLt

theorem measurableSet_pairFirstDifference (n : ℕ) :
    MeasurableSet (pairFirstDifference (I := I) n) :=
  (measurableSet_pairCommonPrefix n).inter
    (measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
      ((measurable_pi_apply n).comp measurable_snd)).compl

theorem pairFirstDifference_disjoint : Pairwise (Disjoint on (pairFirstDifference (I := I))) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro z hn hm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact hn.2 ((mem_pairCommonPrefix_iff z m).mp hm.1 n h)
  · exact hm.2 ((mem_pairCommonPrefix_iff z n).mp hn.1 m h)

theorem iUnion_pairFirstDifference :
    (⋃ n : ℕ,pairFirstDifference (I := I) n)={z : (ℕ → I)×(ℕ → I) | z.1≠z.2} := by
  classical
  ext z
  constructor
  · intro hz hxy
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact hn.2 (congrFun hxy n)
  · intro hxy
    have he : ∃ n : ℕ,z.1 n≠z.2 n := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    refine mem_iUnion.mpr ⟨Nat.find he,?_,Nat.find_spec he⟩
    apply (mem_pairCommonPrefix_iff z _).mpr
    intro k hk
    exact Classical.byContradiction (Nat.find_min he hk)

theorem pair_measure_firstDifference_decomposition
    (μ : Measure ((ℕ → I)×(ℕ → I))) (hdiag : μ {z | z.1=z.2}=0) :
    μ=Measure.sum (fun n : ℕ => μ.restrict (pairFirstDifference n)) := by
  have hfull : μ (⋃ n : ℕ,pairFirstDifference n)ᶜ=0 := by
    rw [iUnion_pairFirstDifference]
    simpa only [compl_ofPred,not_not] using hdiag
  have hr : μ.restrict (⋃ n : ℕ,pairFirstDifference n)=μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact hfull
  exact hr.symm.trans (Measure.restrict_iUnion pairFirstDifference_disjoint measurableSet_pairFirstDifference)

theorem lintegral_pair_firstDifference_decomposition
    (μ : Measure ((ℕ → I)×(ℕ → I))) (hdiag : μ {z | z.1=z.2}=0)
    (f : ((ℕ → I)×(ℕ → I)) → ℝ≥0∞) (_hf : Measurable f) :
    (∫⁻ z,f z ∂μ)=∑' n : ℕ,∫⁻ z,f z ∂μ.restrict (pairFirstDifference n) := by
  calc
    _ = ∫⁻ z,f z ∂Measure.sum (fun n : ℕ => μ.restrict (pairFirstDifference n)) :=
      congrArg (fun η : Measure ((ℕ → I)×(ℕ → I)) => ∫⁻ z,f z ∂η)
        (pair_measure_firstDifference_decomposition μ hdiag)
    _ = _ := by rw [lintegral_sum_measure]

end HarmonicMeasure.Symbolic

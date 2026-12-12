module

public import HarmonicMeasure.BernoulliPrefix
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! Actual independent Bernoulli pairs and coincidence probabilities. The null
diagonal is derived from the genuine finite-prefix probability, not assumed. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def pairCommonPrefix (n : ℕ) : Set ((ℕ → I) × (ℕ → I)) :=
  {z | futureBlock n z.1=futureBlock n z.2}

theorem futureCylinder_eq_block_preimage {n : ℕ} (w : Fin n → I) :
    futureCylinder w=futureBlock n ⁻¹' {w} := by
  ext x
  simp only [futureCylinder,mem_ofPred_eq,mem_preimage,mem_singleton_iff,funext_iff,futureBlock]

theorem measurableSet_pairCommonPrefix (n : ℕ) : MeasurableSet (pairCommonPrefix (I := I) n) :=
  measurableSet_eq_fun ((measurable_futureBlock n).comp measurable_fst)
    ((measurable_futureBlock n).comp measurable_snd)

theorem bernoulli_pairCommonPrefix (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    ((bernoulliSequence p).prod (bernoulliSequence p)) (pairCommonPrefix n)=
      (∑ i : I,p {i}^2)^n := by
  classical
  let ν := bernoulliSequence p
  let μ := ν.prod ν
  have hB (w : Fin n → I) : MeasurableSet ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w}) :=
    ((measurable_futureBlock n).comp measurable_fst) (measurableSet_singleton w)
  have heq (w : Fin n → I) :
      ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w})∩pairCommonPrefix n=
      (futureBlock n ⁻¹' {w})×ˢ(futureBlock n ⁻¹' {w}) := by
    ext z
    change (futureBlock n z.1=w ∧ futureBlock n z.1=futureBlock n z.2) ↔
      (futureBlock n z.1=w ∧ futureBlock n z.2=w)
    exact ⟨fun h => ⟨h.1,h.2.symm.trans h.1⟩,fun h => ⟨h.1,h.1.trans h.2.symm⟩⟩
  have hsum := sum_measure_preimage_singleton (μ := μ.restrict (pairCommonPrefix n))
    Finset.univ (f := fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) (fun w _ => hB w)
  rw [Finset.coe_univ,preimage_univ,Measure.restrict_apply_univ] at hsum
  calc
    _ = ∑ w : Fin n → I,(∏ j,p {w j})*(∏ j,p {w j}) := by
      rw [←hsum]
      apply Finset.sum_congr rfl
      intro w _
      rw [Measure.restrict_apply (hB w),heq]
      change (ν.prod ν) ((futureBlock n ⁻¹' {w})×ˢ(futureBlock n ⁻¹' {w}))=_
      rw [Measure.prod_prod]
      rw [←futureCylinder_eq_block_preimage,bernoulli_futureCylinder]
    _ = ∑ w : Fin n → I,∏ j,p {w j}^2 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [←Finset.prod_mul_distrib]
      simp only [pow_two]
    _ = ∏ _j : Fin n,∑ i : I,p {i}^2 :=
      (Fintype.prod_sum (fun (_j : Fin n) (i : I) => p {i}^2)).symm
    _ = _ := by simp

theorem bernoulli_pair_diagonal_null (p : Measure I) [IsProbabilityMeasure p]
    (hp : (∑ i : I,p {i}^2)<1) :
    ((bernoulliSequence p).prod (bernoulliSequence p)) {z | z.1=z.2}=0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp)
  exact Eventually.of_forall fun n => by
    rw [←bernoulli_pairCommonPrefix p n]
    exact measure_mono (fun z hz => by change futureBlock n z.1=futureBlock n z.2;exact congrArg (futureBlock n) hz)

theorem bernoulli_pair_prefix_restrict (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    ((bernoulliSequence p).prod (bernoulliSequence p)).restrict
        ((futureCylinder w)×ˢ(futureCylinder w))=
      (bernoulliSequence p (futureCylinder w))^2 •
        ((bernoulliSequence p).prod (bernoulliSequence p)).map
          (Prod.map (prefixConcat w) (prefixConcat w)) := by
  rw [←Measure.prod_restrict]
  simp only [bernoulli_restrict_prefix_eq,Measure.prod_smul_left,Measure.prod_smul_right]
  rw [Measure.map_prod_map _ _ (measurable_prefixConcat w) (measurable_prefixConcat w)]
  simp only [smul_smul,pow_two]

end HarmonicMeasure.Symbolic

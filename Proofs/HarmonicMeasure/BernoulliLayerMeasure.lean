module

public import HarmonicMeasure.BernoulliFirstDifference

@[expose] public section


/-! Each actual first-difference layer is the sum of genuine common-prefix
pushforwards of the actual first-digit-crossing restriction. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def pairCross : Set ((ℕ → I)×(ℕ → I)) := {z | z.1 0≠z.2 0}

def pairPrefixMap {n : ℕ} (w : Fin n → I) : ((ℕ → I)×(ℕ → I)) → ((ℕ → I)×(ℕ → I)) :=
  Prod.map (prefixConcat w) (prefixConcat w)

theorem measurable_pairPrefixMap {n : ℕ} (w : Fin n → I) : Measurable (pairPrefixMap w) :=
  ((measurable_prefixConcat w).comp measurable_fst).prodMk
    ((measurable_prefixConcat w).comp measurable_snd)

theorem pairPrefixMap_preimage_layer {n : ℕ} (w : Fin n → I) :
    pairPrefixMap w ⁻¹' pairFirstDifference n=pairCross := by
  ext z
  simp [pairPrefixMap,pairFirstDifference,pairCommonPrefix,futureBlock_prefixConcat,prefixConcat,pairCross]

theorem measure_prefix_partition (μ : Measure ((ℕ → I)×(ℕ → I))) (n : ℕ) :
    μ=Measure.sum (fun w : Fin n → I => μ.restrict
      ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w})) := by
  classical
  let f : ((ℕ → I)×(ℕ → I)) → (Fin n → I) := fun z => futureBlock n z.1
  have hU : (⋃ w : Fin n → I,f ⁻¹' {w})=univ := by ext z;simp
  have hd : Pairwise (Disjoint on (fun w : Fin n → I => f ⁻¹' {w})) := by
    intro w v hwv
    exact (Set.disjoint_singleton.mpr hwv).preimage f
  have hm (w : Fin n → I) : MeasurableSet (f ⁻¹' {w}) :=
    ((measurable_futureBlock n).comp measurable_fst) (measurableSet_singleton w)
  calc
    μ=μ.restrict (⋃ w : Fin n → I,f ⁻¹' {w}) := by rw [hU,Measure.restrict_univ]
    _=Measure.sum _ := Measure.restrict_iUnion hd hm

theorem bernoulli_prefix_layer_restrict (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    (((bernoulliSequence p).prod (bernoulliSequence p)).restrict (pairFirstDifference n)).restrict
        ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w})=
      (bernoulliSequence p (futureCylinder w))^2 •
        (((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross).map (pairPrefixMap w) := by
  let μ := (bernoulliSequence p).prod (bernoulliSequence p)
  have hf : MeasurableSet ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w}) :=
    ((measurable_futureBlock n).comp measurable_fst) (measurableSet_singleton w)
  have hset : ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w})∩pairFirstDifference n=
      pairFirstDifference n∩((futureCylinder w)×ˢ(futureCylinder w)) := by
    ext z
    simp only [futureCylinder_eq_block_preimage,pairFirstDifference,pairCommonPrefix,
      mem_inter_iff,mem_preimage,mem_singleton_iff,mem_prod,mem_ofPred_eq]
    exact ⟨fun h => ⟨h.2,h.1,h.2.1.symm.trans h.1⟩,fun h => ⟨h.2.1,h.1⟩⟩
  calc
    _ = (μ.restrict ((futureCylinder w)×ˢ(futureCylinder w))).restrict (pairFirstDifference n) := by
      rw [Measure.restrict_restrict hf,Measure.restrict_restrict (measurableSet_pairFirstDifference n),hset]
    _ = _ := by
      rw [bernoulli_pair_prefix_restrict,Measure.restrict_smul]
      change (bernoulliSequence p (futureCylinder w))^2 •
        (((bernoulliSequence p).prod (bernoulliSequence p)).map (pairPrefixMap w)).restrict (pairFirstDifference n)=_
      rw [Measure.restrict_map (measurable_pairPrefixMap w) (measurableSet_pairFirstDifference n),
        pairPrefixMap_preimage_layer]

theorem measurableSet_pairCross : MeasurableSet (pairCross (I := I)) :=
  (measurableSet_eq_fun ((measurable_pi_apply 0).comp measurable_fst)
    ((measurable_pi_apply 0).comp measurable_snd)).compl

theorem bernoulli_layer_measure_decomposition (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    ((bernoulliSequence p).prod (bernoulliSequence p)).restrict (pairFirstDifference n)=
      Measure.sum (fun w : Fin n → I => (bernoulliSequence p (futureCylinder w))^2 •
        (((bernoulliSequence p).prod (bernoulliSequence p)).restrict pairCross).map (pairPrefixMap w)) := by
  calc
    _ = Measure.sum (fun w : Fin n → I =>
        (((bernoulliSequence p).prod (bernoulliSequence p)).restrict (pairFirstDifference n)).restrict
          ((fun z : (ℕ → I)×(ℕ → I) => futureBlock n z.1) ⁻¹' {w})) :=
      measure_prefix_partition _ n
    _ = _ := by
      congr 1
      funext w
      exact bernoulli_prefix_layer_restrict p w

end HarmonicMeasure.Symbolic

module

public import HarmonicMeasure.OneSidedSMB
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.ZeroOne

@[expose] public section


/-! Actual one-sided Bernoulli probabilities, prefix laws and tail independence.
Adapted proof reuse: Kittle--Kogler ExactOverlaps, revision
99c43adec5c5127ff9a65663641fe51f57c8f7d3, SelfSimilar/BernoulliBlocks.lean
and BernoulliHeadTail.lean (BSD-0-Clause, copyright2026 Constantin Kogler).
This adapts the block-map and independence proofs to arbitrary prefix length
and our actual shift. Exact source hashes and retained notices are recorded in
docs/attribution.md. No ExactOverlaps import is introduced. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def bernoulliSequence (p : Measure I) [IsProbabilityMeasure p] : Measure (ℕ → I) :=
  Measure.infinitePi (fun _ : ℕ => p)

instance bernoulliSequence_isProbability (p : Measure I) [IsProbabilityMeasure p] :
    IsProbabilityMeasure (bernoulliSequence p) := by
  unfold bernoulliSequence
  infer_instance

theorem measurable_futureBlock (n : ℕ) : Measurable (futureBlock (I := I) n) := by
  exact Measurable.of_eval (fun k => measurable_pi_apply (k : ℕ))

theorem measurable_shiftPlus_iterate (n : ℕ) :
    Measurable (shiftPlus^[n] : (ℕ → I) → ℕ → I) := by
  have h : Measurable (shiftPlus : (ℕ → I) → ℕ → I) :=
    Measurable.of_eval fun k => measurable_pi_apply (k+1)
  exact h.iterate n

theorem bernoulli_futureBlock_map (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    (bernoulliSequence p).map (futureBlock n)=Measure.pi (fun _ : Fin n => p) := by
  change (Measure.infinitePi (fun _ : ℕ => p)).map (fun (x : ℕ → I) (k : Fin n) => x k)=_
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,Measure.infinitePi_eq_pi]

theorem bernoulli_shift_iterate_map (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    (bernoulliSequence p).map shiftPlus^[n]=bernoulliSequence p := by
  have hθ : (shiftPlus^[n] : (ℕ → I) → ℕ → I)=(fun x k => x (k+n)) := by
    funext x k
    exact iterate_shiftPlus_apply n x k
  rw [hθ]
  exact Measure.map_infinitePi_infinitePi_of_inj (fun _ _ h => Nat.add_right_cancel h)

theorem bernoulli_futureCylinder (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    bernoulliSequence p (futureCylinder w)=∏ j,p {w j} := by
  have hset : futureCylinder w=futureBlock n ⁻¹' {w} := by
    ext x
    simp only [futureCylinder,mem_ofPred_eq,mem_preimage,mem_singleton_iff,
      funext_iff,futureBlock]
  rw [hset,←Measure.map_apply (measurable_futureBlock n) (measurableSet_singleton w),
    bernoulli_futureBlock_map,Measure.pi_singleton]

theorem bernoulli_prefix_indep_tail (p : Measure I) [IsProbabilityMeasure p] (n : ℕ) :
    IndepFun (futureBlock n) shiftPlus^[n] (bernoulliSequence p) := by
  let σ : ℕ → MeasurableSpace (ℕ → I) :=
    fun j => MeasurableSpace.comap (fun x : ℕ → I => x j) inferInstance
  have hind : iIndepFun (fun j (x : ℕ → I) => x j) (bernoulliSequence p) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hσ : ∀ j,σ j≤(inferInstance : MeasurableSpace (ℕ → I)) :=
    fun j => (measurable_pi_apply j).comap_le
  have hs := indep_biSup_compl hσ hind.iIndep {j | j<n}
  change Indep (MeasurableSpace.comap (futureBlock n) inferInstance)
    (MeasurableSpace.comap shiftPlus^[n] inferInstance) (bernoulliSequence p)
  apply indep_of_indep_of_le hs
  · change MeasurableSpace.comap (fun (x : ℕ → I) (k : Fin n) => x k) inferInstance≤_
    rw [MeasurableSpace.comap_process_pi]
    apply iSup_le
    intro j
    exact le_iSup_of_le (j : ℕ) (le_iSup_of_le j.isLt le_rfl)
  · have hθ : (shiftPlus^[n] : (ℕ → I) → ℕ → I)=(fun x k => x (k+n)) := by
      funext x k
      exact iterate_shiftPlus_apply n x k
    rw [hθ,MeasurableSpace.comap_process_pi]
    apply iSup_le
    intro k
    exact le_iSup_of_le (k+n) (le_iSup_of_le (by change ¬k+n<n;omega) le_rfl)

theorem bernoulli_prefix_tail_event (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) (D : Set (ℕ → I)) (hD : MeasurableSet D) :
    bernoulliSequence p (futureCylinder w∩shiftPlus^[n] ⁻¹' D)=
      bernoulliSequence p (futureCylinder w)*bernoulliSequence p D := by
  have h := (bernoulli_prefix_indep_tail p n).measure_inter_preimage_eq_mul
    {w} D (measurableSet_singleton w) hD
  have hset : futureBlock n ⁻¹' {w}=futureCylinder w := by
    ext x
    simp only [futureCylinder,mem_ofPred_eq,mem_preimage,mem_singleton_iff,
      funext_iff,futureBlock]
  rw [hset] at h
  rw [←Measure.map_apply (measurable_shiftPlus_iterate n) hD,
    bernoulli_shift_iterate_map] at h
  exact h

end HarmonicMeasure.Symbolic
#print axioms HarmonicMeasure.Symbolic.bernoulliSequence_isProbability
#print axioms HarmonicMeasure.Symbolic.measurable_futureBlock
#print axioms HarmonicMeasure.Symbolic.measurable_shiftPlus_iterate
#print axioms HarmonicMeasure.Symbolic.bernoulli_futureBlock_map
#print axioms HarmonicMeasure.Symbolic.bernoulli_shift_iterate_map
#print axioms HarmonicMeasure.Symbolic.bernoulli_futureCylinder
#print axioms HarmonicMeasure.Symbolic.bernoulli_prefix_indep_tail
#print axioms HarmonicMeasure.Symbolic.bernoulli_prefix_tail_event

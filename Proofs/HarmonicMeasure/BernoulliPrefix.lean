module

public import HarmonicMeasure.BernoulliSequence

@[expose] public section


/-! Actual prefix insertion and the exact restriction law of the Bernoulli
probability. Zero-weight words are retained; no conditional division is used. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
namespace HarmonicMeasure.Symbolic
open FractalGeometry
variable {I : Type*} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

def prefixConcat {n : ℕ} (w : Fin n → I) (x : ℕ → I) (k : ℕ) : I :=
  if hk : k<n then w ⟨k,hk⟩ else x (k-n)

theorem measurable_prefixConcat {n : ℕ} (w : Fin n → I) : Measurable (prefixConcat w) := by
  apply Measurable.of_eval
  intro k
  by_cases hk : k<n
  · simpa only [prefixConcat,dif_pos hk] using (measurable_const (a := w ⟨k,hk⟩))
  · simpa only [prefixConcat,dif_neg hk] using measurable_pi_apply (k-n)

theorem futureBlock_prefixConcat {n : ℕ} (w : Fin n → I) (x : ℕ → I) :
    futureBlock n (prefixConcat w x)=w := by
  funext k
  simp [futureBlock,prefixConcat,k.isLt]

theorem shift_prefixConcat {n : ℕ} (w : Fin n → I) (x : ℕ → I) :
    shiftPlus^[n] (prefixConcat w x)=x := by
  funext k
  have hk : ¬k+n<n := by omega
  simp [iterate_shiftPlus_apply,prefixConcat,hk]

theorem prefixConcat_shift_of_mem {n : ℕ} (w : Fin n → I) {x : ℕ → I}
    (hx : x∈futureCylinder w) : prefixConcat w (shiftPlus^[n] x)=x := by
  funext k
  by_cases hk : k<n
  · simpa [prefixConcat,hk] using (hx ⟨k,hk⟩).symm
  · simp [prefixConcat,hk,iterate_shiftPlus_apply,Nat.sub_add_cancel (Nat.le_of_not_gt hk)]

theorem bernoulli_restrict_prefix_tail_map (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    ((bernoulliSequence p).restrict (futureCylinder w)).map shiftPlus^[n]=
      bernoulliSequence p (futureCylinder w) • bernoulliSequence p := by
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply (measurable_shiftPlus_iterate n) hD,
    Measure.restrict_apply ((measurable_shiftPlus_iterate n) hD)]
  simpa only [Measure.smul_apply,smul_eq_mul,inter_comm] using bernoulli_prefix_tail_event p w D hD

theorem bernoulli_restrict_prefix_eq (p : Measure I) [IsProbabilityMeasure p]
    {n : ℕ} (w : Fin n → I) :
    (bernoulliSequence p).restrict (futureCylinder w)=
      bernoulliSequence p (futureCylinder w) • (bernoulliSequence p).map (prefixConcat w) := by
  have hm : (((bernoulliSequence p).restrict (futureCylinder w)).map shiftPlus^[n]).map
      (prefixConcat w)=(bernoulliSequence p).restrict (futureCylinder w) := by
    rw [Measure.map_map (measurable_prefixConcat w) (measurable_shiftPlus_iterate n)]
    calc
      _ = ((bernoulliSequence p).restrict (futureCylinder w)).map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (measurableSet_futureCylinder w)] with x hx
        exact prefixConcat_shift_of_mem w hx
      _ = _ := Measure.map_id
  rw [bernoulli_restrict_prefix_tail_map,Measure.map_smul] at hm
  exact hm.symm
  exact (measurable_prefixConcat w).aemeasurable

end HarmonicMeasure.Symbolic

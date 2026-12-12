module

public import AnnularAboveScale

@[expose] public section


/-! Literal first prefix whose actual contraction product is ≤rho.
This preserves the manuscript's non-strict stopping convention. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [Nontrivial X]
  [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem exists_wordRadius_le (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ) :
    ∃ n : ℕ,S.wordRadius x n≤ρ := by
  obtain ⟨n,hn⟩ := (S.wordRadius_tendsto_zero x).eventually (gt_mem_nhds hρ) |>.exists
  exact ⟨n,hn.le⟩

def actualStopIndex (x : ℕ → I) (ρ : ℝ) : ℕ :=
  if hρ : 0<ρ then Nat.find (exists_wordRadius_le S x hρ) else 0

theorem wordRadius_actualStopIndex_le (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ) :
    S.wordRadius x (actualStopIndex S x ρ)≤ρ := by
  simp only [actualStopIndex,dif_pos hρ]
  exact Nat.find_spec (exists_wordRadius_le S x hρ)

theorem lt_wordRadius_before_actualStopIndex (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ)
    (k : ℕ) (hk : k<actualStopIndex S x ρ) : ρ<S.wordRadius x k := by
  apply lt_of_not_ge
  apply Nat.find_min (exists_wordRadius_le S x hρ)
  simpa only [actualStopIndex,dif_pos hρ] using hk

theorem actualStopIndex_pos (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    0<actualStopIndex S x ρ := by
  apply Nat.pos_of_ne_zero
  intro he
  have h := wordRadius_actualStopIndex_le S x hρ
  rw [he,S.wordRadius_zero] at h
  linarith

def stoppedWords (ρ : ℝ) : Set (List I) :=
  {w | w≠[] ∧ (S.wordRatio w : ℝ)≤ρ ∧ ρ<(S.wordRatio w.tail : ℝ)}

def actualStoppedWord (x : ℕ → I) (ρ : ℝ) : List I :=
  PiNat.res x (actualStopIndex S x ρ)

theorem res_tail_eq_previous (x : ℕ → I) (n : ℕ) (hn : 0<n) :
    (PiNat.res x n).tail=PiNat.res x (n-1) := by
  cases n with
  | zero => omega
  | succ n => simp only [PiNat.res_succ,List.tail_cons,Nat.add_sub_cancel]

theorem actualStoppedWord_mem (x : ℕ → I) {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    actualStoppedWord S x ρ∈stoppedWords S ρ := by
  have hn := actualStopIndex_pos S x hρ hρ1
  refine ⟨?_,?_,?_⟩
  · intro he
    have hl := congrArg List.length he
    simp only [actualStoppedWord,PiNat.res_length,List.length_nil] at hl
    omega
  · exact wordRadius_actualStopIndex_le S x hρ
  · change ρ<(S.wordRatio (PiNat.res x (actualStopIndex S x ρ)).tail : ℝ)
    rw [res_tail_eq_previous x _ hn]
    exact lt_wordRadius_before_actualStopIndex S x hρ _ (Nat.sub_lt hn (by omega))

theorem stoppedWords_finite {ρ : ℝ} (hρ : 0<ρ) : (stoppedWords S ρ).Finite := by
  let N := Nat.ceil (Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)))
  apply (List.finite_length_le I (N+1)).subset
  intro w hw
  have hl := (actual_word_length_lt_log_scale S hρ w.tail hw.2.2).le.trans
    (Nat.le_ceil (Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ))))
  have hl' : w.tail.length≤N := by exact_mod_cast hl
  cases w with
  | nil => exact False.elim (hw.1 rfl)
  | cons i w =>
    change w.length+1≤N+1
    exact Nat.add_le_add_right hl' 1

end HarmonicMeasure.Annular

module

public import AnnularStopping

@[expose] public section


/-! The literal first-crossing words form an actual finite symbolic
partition. Their actual coded-cylinder weights sum to one. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [Nontrivial X]
  [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

def stoppedFinset (ρ : ℝ) (hρ : 0<ρ) : Finset (List I) :=
  (stoppedWords_finite S hρ).toFinset

theorem mem_stoppedFinset {ρ : ℝ} (hρ : 0<ρ) (w : List I) :
    w∈stoppedFinset S ρ hρ ↔ w∈stoppedWords S ρ := by
  simp only [stoppedFinset,Set.Finite.mem_toFinset]

theorem stopped_prefix_length_eq_index {ρ : ℝ} (hρ : 0<ρ) (w : List I)
    (hw : w∈stoppedWords S ρ) (x : ℕ → I) (hx : x∈symbolicCylinder w) :
    w.length=actualStopIndex S x ρ := by
  have hn : 0<w.length := by
    cases w with
    | nil => exact False.elim (hw.1 rfl)
    | cons i w => simp
  have hp : PiNat.res x w.length=w := hx
  have hW : S.wordRadius x w.length≤ρ := by
    simpa only [SimilaritySystem.wordRadius,hp] using hw.2.1
  have hTail : w.tail=PiNat.res x (w.length-1) := by
    exact (congrArg List.tail hp).symm.trans (res_tail_eq_previous x _ hn)
  have hParent : ρ<S.wordRadius x (w.length-1) := by
    simpa only [SimilaritySystem.wordRadius,hTail] using hw.2.2
  have hMin : actualStopIndex S x ρ≤w.length := by
    simpa only [actualStopIndex,dif_pos hρ] using Nat.find_min' (exists_wordRadius_le S x hρ) hW
  have hOther : w.length≤actualStopIndex S x ρ := by
    by_contra hh
    have hl : actualStopIndex S x ρ≤w.length-1 := by omega
    have hmono := S.wordRadius_antitone x hl
    have hStop := wordRadius_actualStopIndex_le S x hρ
    linarith
  exact le_antisymm hOther hMin

theorem stopped_symbolicCylinders_disjoint {ρ : ℝ} (hρ : 0<ρ) :
    PairwiseDisjoint (stoppedWords S ρ) symbolicCylinder := by
  intro u hu v hv hne
  apply Set.disjoint_left.mpr
  intro x hxu hxv
  apply hne
  have hlen : u.length=v.length :=
    (stopped_prefix_length_eq_index S hρ u hu x hxu).trans
      (stopped_prefix_length_eq_index S hρ v hv x hxv).symm
  have he : PiNat.res x v.length=u := by simpa only [symbolicCylinder,mem_setOf_eq,hlen] using hxu
  exact he.symm.trans hxv

theorem stopped_symbolicCylinders_cover {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    (⋃ w∈stoppedFinset S ρ hρ,symbolicCylinder w)=univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  refine ⟨actualStoppedWord S x ρ,?_ ,?_⟩
  · exact (mem_stoppedFinset S hρ _).mpr (actualStoppedWord_mem S x hρ hρ1)
  · simp only [symbolicCylinder,mem_setOf_eq,actualStoppedWord,PiNat.res_length]

theorem stopped_cylinder_mass_eq_one (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    (∑ w∈stoppedFinset S ρ hρ,ν.real (symbolicCylinder w))=1 := by
  have hd : PairwiseDisjoint (stoppedFinset S ρ hρ : Set (List I)) symbolicCylinder := by
    intro u hu v hv hne
    exact stopped_symbolicCylinders_disjoint S hρ
      ((mem_stoppedFinset S hρ u).mp hu) ((mem_stoppedFinset S hρ v).mp hv) hne
  rw [←measureReal_biUnion_finset (μ := ν) hd (fun w _ => symbolicCylinder_measurable S w),
    stopped_symbolicCylinders_cover S hρ hρ1]
  simp

theorem actual_stopped_cylinder_mass_eq_one (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    (∑ w∈stoppedFinset S ρ hρ,(S.codedMeasure ν).real (S.attractorCylinder w))=1 := by
  simp_rw [actual_cylinder_mass_eq_prefix S ν]
  exact stopped_cylinder_mass_eq_one S ν hρ hρ1

end HarmonicMeasure.Annular

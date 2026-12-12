module

public import AnnularLogDepth
public import Mathlib.Data.Set.Finite.List

@[expose] public section


/-! The complete, actual collection of words above a positive scale is
finite. Its actual coded-cylinder mass has the source logarithmic bound. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [Nontrivial X]
  [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

def aboveScaleWords (ρ : ℝ) : Set (List I) := {w | ρ<(S.wordRatio w : ℝ)}

theorem aboveScaleWords_finite {ρ : ℝ} (hρ : 0<ρ) : (aboveScaleWords S ρ).Finite := by
  let N := Nat.ceil (Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)))
  apply (List.finite_length_le I N).subset
  intro w hw
  have hl := (actual_word_length_lt_log_scale S hρ w hw).le.trans
    (Nat.le_ceil (Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ))))
  exact_mod_cast hl

def aboveScaleFinset (ρ : ℝ) (hρ : 0<ρ) : Finset (List I) :=
  (aboveScaleWords_finite S hρ).toFinset

theorem mem_aboveScaleFinset {ρ : ℝ} (hρ : 0<ρ) (w : List I) :
    w∈aboveScaleFinset S ρ hρ ↔ ρ<(S.wordRatio w : ℝ) := by
  simp only [aboveScaleFinset,Set.Finite.mem_toFinset,aboveScaleWords,mem_setOf_eq]

theorem complete_ancestor_cylinder_mass_log_bound (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) :
    (∑ w∈aboveScaleFinset S ρ hρ,(S.codedMeasure ν).real (S.attractorCylinder w))≤
      2+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)) :=
  actual_ancestor_cylinder_mass_log_bound S ν hρ hρ1 _
    (fun w hw => (mem_aboveScaleFinset S hρ w).mp hw)

end HarmonicMeasure.Annular

module

public import AnnularCylinderMass
public import HarmonicMeasure.SelfSimilarScales
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! The source logarithmic ancestor bound from actual variable products.
The positive maximal contraction and finite-depth mass estimate are proved;
no number-of-levels or ancestor mass estimate is a hypothesis. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Annular

variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [Nontrivial X]
  [CompleteSpace X] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I] [MeasurableSpace X] [BorelSpace X]
variable (S : SimilaritySystem I X)

theorem maximal_contraction_real_pos : 0<(S.maxRatio : ℝ) := by
  let i : I := Classical.choice (inferInstance : Nonempty I)
  have hp : (0 : ℝ)<(Dilation.ratio (S.maps i) : ℝ) := by
    exact_mod_cast Dilation.ratio_pos (S.maps i)
  have hl : (Dilation.ratio (S.maps i) : ℝ)≤(S.maxRatio : ℝ) := by
    exact_mod_cast S.ratio_le_max i
  exact hp.trans_le hl

theorem actual_word_length_lt_log_scale {ρ : ℝ} (hρ : 0<ρ) (w : List I)
    (hw : ρ<(S.wordRatio w : ℝ)) :
    (w.length : ℝ)<Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)) := by
  have hq := maximal_contraction_real_pos S
  have hq1 : (S.maxRatio : ℝ)<1 := by exact_mod_cast S.maxRatio_lt_one
  have hDen : 0< -Real.log (S.maxRatio : ℝ) := neg_pos.mpr (Real.log_neg hq hq1)
  have hW : (S.wordRatio w : ℝ)≤(S.maxRatio : ℝ)^w.length := by
    exact_mod_cast S.wordRatio_le_max_pow w
  have hLog := Real.log_lt_log hρ (hw.trans_le hW)
  rw [Real.log_pow] at hLog
  apply (lt_div_iff₀ hDen).mpr
  rw [one_div,Real.log_inv]
  nlinarith

theorem actual_ancestor_cylinder_mass_log_bound (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : 0<ρ) (hρ1 : ρ<1) (A : Finset (List I))
    (hA : ∀ w∈A,ρ<(S.wordRatio w : ℝ)) :
    (∑ w∈A,(S.codedMeasure ν).real (S.attractorCylinder w))≤
      2+Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ)) := by
  have hq := maximal_contraction_real_pos S
  have hq1 : (S.maxRatio : ℝ)<1 := by exact_mod_cast S.maxRatio_lt_one
  have hDen : 0< -Real.log (S.maxRatio : ℝ) := neg_pos.mpr (Real.log_neg hq hq1)
  have hEll : 0<Real.log (1/ρ) := by
    rw [one_div,Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hρ hρ1)
  let L : ℝ := Real.log (1/ρ)/(-Real.log (S.maxRatio : ℝ))
  have hL : 0<L := div_pos hEll hDen
  let N := Nat.ceil L
  have hCeil : L≤(N : ℝ) := Nat.le_ceil L
  have hLen : ∀ w∈A,w.length≤N := by
    intro w hw
    have hl := (actual_word_length_lt_log_scale S hρ w (hA w hw)).le.trans hCeil
    exact_mod_cast hl
  have hBound := actual_cylinder_mass_through_depth_le S ν N A hLen
  have hN : (N : ℝ)<L+1 := Nat.ceil_lt_add_one hL.le
  have hB : (N : ℝ)+1≤2+L := by linarith
  exact hBound.trans hB

end HarmonicMeasure.Annular

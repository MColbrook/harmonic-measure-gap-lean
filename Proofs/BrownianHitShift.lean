module

public import BrownianAveragedExit
public import MarkovProcess.Path.ExitTimeShift

@[expose] public section


/-! The literal finite-hit event and its pathwise deterministic-shift
invariance before first exit. This is a path statement, not an assumed
harmonicity property of a hitting-probability function.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

def brownianHitEvent (d : ℕ) (U B : Set (Ambient d)) :
    Set (MarkovProcess.ContinuousPath (Ambient d)) :=
  {omega | exitTime U omega < ⊤ ∧ omega ((exitTimeTop U omega).untopD 0) ∈ B}

theorem measurableSet_brownianHitEvent (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (B : Set (Ambient d)) (hB : MeasurableSet B) : MeasurableSet (brownianHitEvent d U B) :=
  (measurableSet_exitTime_lt_top U hU).inter (measurable_eval_untopD_exitTimeTop U hU hB)

theorem brownianExitLaw_apply_hitEvent (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (x : Ambient d) (B : Set (Ambient d)) (hB : MeasurableSet B) :
    brownianExitLaw d U hU x B = MarkovProcess.brownianMotionE x (brownianHitEvent d U B) :=
  MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply
    MarkovProcess.isConservative_heatSemigroupE U hU x hB

theorem brownianHitEvent_shift_iff (d : ℕ) (U B : Set (Ambient d))
    (omega : MarkovProcess.ContinuousPath (Ambient d)) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < exitTime U omega) :
    shift t omega ∈ brownianHitEvent d U B ↔ omega ∈ brownianHitEvent d U B := by
  have he := exitTime_shift_add U omega t ht
  have hfin : exitTime U (shift t omega) < ⊤ ↔ exitTime U omega < ⊤ := by
    rw [←he, ENNReal.add_lt_top]
    exact (and_iff_left ENNReal.coe_lt_top).symm
  have hcoord (hf : exitTime U omega < ⊤) :
      shift t omega ((exitTimeTop U (shift t omega)).untopD 0) =
        omega ((exitTimeTop U omega).untopD 0) := by
    have hsf := hfin.mpr hf
    rw [untopD_exitTimeTop_eq_toNNReal U _ hsf.ne, untopD_exitTimeTop_eq_toNNReal U _ hf.ne,
      shift_apply]
    have ha := congrArg ENNReal.toNNReal he
    rw [ENNReal.toNNReal_add hsf.ne ENNReal.coe_ne_top, ENNReal.toNNReal_coe] at ha
    rw [add_comm, ha]
  constructor
  · intro h
    have hf := hfin.mp h.1
    exact ⟨hf, by rw [←hcoord hf]; exact h.2⟩
  · intro h
    exact ⟨hfin.mpr h.1, by rw [hcoord h.1]; exact h.2⟩

theorem exitTime_pos_of_mem_open (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (omega : MarkovProcess.ContinuousPath (Ambient d)) (h0 : omega 0 ∈ U) :
    0 < exitTime U omega := by
  apply lt_of_not_ge
  intro hle
  have hh := (exitTime_le_iff_mem_hitsSetBy U hU 0 omega).mp (by simpa using hle)
  obtain ⟨s, hnot⟩ := hh
  have hs0 : (s : ℝ≥0) = 0 := le_antisymm s.2 (by positivity)
  have hn : omega 0 ∉ U := by simpa only [hs0, mem_compl_iff] using hnot
  exact hn h0


end HarmonicMeasure.Heat

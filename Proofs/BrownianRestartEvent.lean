module

public import BrownianHitMeanValue

@[expose] public section


/-!
Restart of Brownian paths on Borel landing events. The pathwise shift extends the exit-time shift argument of Scott Armstrong's MarkovProcess library to non-strict stopping order. The strong Markov property gives the formula for the stopped event.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem exitTime_shift_add_of_le (d : ℕ) (U : Set (Ambient d))
    (omega : MarkovProcess.ContinuousPath (Ambient d)) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) ≤ exitTime U omega) :
    exitTime U (shift t omega)+(t : ℝ≥0∞)=exitTime U omega := by
  apply le_antisymm
  · rw [le_exitTime_iff]
    intro v hv
    have hle : exitTime U omega ≤ v := exitTime_le_of_notMem U omega v hv
    have htv : t ≤ v := ENNReal.coe_le_coe.mp (ht.trans hle)
    have hbad : shift t omega (v-t)∉U := by
      rw [shift_apply,add_tsub_cancel_of_le htv]
      exact hv
    calc
      exitTime U (shift t omega)+(t : ℝ≥0∞) ≤ ((v-t : ℝ≥0) : ℝ≥0∞)+t :=
        add_le_add (exitTime_le_of_notMem U (shift t omega) (v-t) hbad) le_rfl
      _ = v := by rw [←ENNReal.coe_add,tsub_add_cancel_of_le htv]
  · rw [←tsub_le_iff_right,le_exitTime_iff]
    intro u hu
    have hle : exitTime U omega ≤ ((t+u : ℝ≥0) : ℝ≥0∞) :=
      exitTime_le_of_notMem U omega (t+u) hu
    rw [tsub_le_iff_right,←ENNReal.coe_add,add_comm]
    exact hle

theorem brownianHitEvent_shift_iff_of_le (d : ℕ) (U B : Set (Ambient d))
    (omega : MarkovProcess.ContinuousPath (Ambient d)) (t : ℝ≥0)
    (ht : (t : ℝ≥0∞) ≤ exitTime U omega) :
    shift t omega∈brownianHitEvent d U B ↔ omega∈brownianHitEvent d U B := by
  have he := exitTime_shift_add_of_le d U omega t ht
  have hfin : exitTime U (shift t omega)<⊤ ↔ exitTime U omega<⊤ := by
    rw [←he,ENNReal.add_lt_top]
    exact (and_iff_left ENNReal.coe_lt_top).symm
  have hcoord (hf : exitTime U omega<⊤) :
      shift t omega ((exitTimeTop U (shift t omega)).untopD 0)=
        omega ((exitTimeTop U omega).untopD 0) := by
    have hsf := hfin.mpr hf
    rw [untopD_exitTimeTop_eq_toNNReal U _ hsf.ne,untopD_exitTimeTop_eq_toNNReal U _ hf.ne,
      shift_apply]
    have ha := congrArg ENNReal.toNNReal he
    rw [ENNReal.toNNReal_add hsf.ne ENNReal.coe_ne_top,ENNReal.toNNReal_coe] at ha
    rw [add_comm,ha]
  constructor
  · intro h
    have hf := hfin.mp h.1
    exact ⟨hf,by rw [←hcoord hf];exact h.2⟩
  · intro h
    exact ⟨hfin.mpr h.1,by rw [hcoord h.1];exact h.2⟩

set_option backward.isDefEq.respectTransparency false in
theorem brownian_restarted_path_event_eq (d : ℕ)
    (V : Set (Ambient d)) (hV : IsOpen V) (x : Ambient d)
    (H : Set (MarkovProcess.ContinuousPath (Ambient d))) (hH : MeasurableSet H) :
    MarkovProcess.brownianMotionE x {omega | exitTime V omega<⊤ ∧
      shift ((exitTime V omega).toNNReal) omega∈H}=
      ∫⁻ y,MarkovProcess.brownianMotionE y H ∂brownianExitLaw d V hV x := by
  let τ := exitTimeTop V
  let F : Set (MarkovProcess.ContinuousPath (Ambient d)) := {omega | exitTime V omega<⊤}
  have hτ := isStoppingTime_exitTime V hV
  have hs := measurable_shift_untopD_stoppingTime τ hτ
  have heval := measurable_eval_untopD_exitTimeTop V hV
  have hRestart := (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d)).continuousProcess_restrict_map_shift_stoppingTime_lt_top
    MarkovProcess.heatSemigroupE MarkovProcess.isConservative_heatSemigroupE
    MarkovProcess.kolmogorovRegular_heatSemigroupE x τ hτ univ MeasurableSet.univ
  have hRestart' : ((MarkovProcess.brownianMotionE x).restrict F).map
      (fun omega => shift ((τ omega).untopD 0) omega)=
      ((MarkovProcess.brownianMotionE x).restrict F).bind
        (fun omega => MarkovProcess.brownianMotionE (omega ((τ omega).untopD 0))) := by
    simpa only [univ_inter,F,τ,MarkovProcess.brownianMotionE,Kernel.comap,Kernel.coe_mk,
      Function.comp_def,exitTimeTop_apply] using hRestart
  have heq := congrArg (fun ν : Measure (MarkovProcess.ContinuousPath (Ambient d)) => ν H) hRestart'
  have hbind : Measurable (fun omega : MarkovProcess.ContinuousPath (Ambient d) =>
      MarkovProcess.brownianMotionE (omega ((τ omega).untopD 0))) := by
    simpa only [Function.comp_def,τ] using MarkovProcess.brownianMotionE.measurable.comp heval
  rw [Measure.map_apply hs hH,Measure.restrict_apply (hH.preimage hs),
    Measure.bind_apply hH hbind.aemeasurable] at heq
  have hM : Measurable (fun y : Ambient d => MarkovProcess.brownianMotionE y H) :=
    MarkovProcess.brownianMotionE.measurable_coe hH
  rw [lintegral_brownianExitLaw d V hV x hM]
  convert heq using 1
  · congr 1
    ext omega
    simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,F,τ,exitTimeTop_apply,untopD_exitTime]
    exact and_comm

theorem brownianExitLaw_le_restart_of_target_inside (d : ℕ)
    (U V : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V)
    (B : Set (Ambient d)) (hB : MeasurableSet B) (hBV : B ⊆ Vᶜ) (x : Ambient d) :
    brownianExitLaw d U hU x B ≤
      ∫⁻ y,brownianExitLaw d U hU y B ∂brownianExitLaw d V hV x := by
  rw [brownianExitLaw_apply_hitEvent d U hU x B hB]
  have hM := measurableSet_brownianHitEvent d U hU B hB
  have hsub : brownianHitEvent d U B ⊆
      {omega | exitTime V omega<⊤ ∧
        shift ((exitTime V omega).toNNReal) omega∈brownianHitEvent d U B} := by
    intro omega h
    have hcoord : omega (exitTime U omega).toNNReal∈B := by
      simpa only [untopD_exitTimeTop_eq_toNNReal U omega h.1.ne] using h.2
    have hle : exitTime V omega ≤ exitTime U omega := by
      have hv := exitTime_le_of_notMem V omega (exitTime U omega).toNNReal (hBV hcoord)
      simpa only [ENNReal.coe_toNNReal h.1.ne] using hv
    have hvf := hle.trans_lt h.1
    refine ⟨hvf,?_⟩
    apply (brownianHitEvent_shift_iff_of_le d U B omega _ ?_).mpr h
    simpa only [ENNReal.coe_toNNReal hvf.ne] using hle
  calc
    _ ≤ MarkovProcess.brownianMotionE x {omega | exitTime V omega<⊤ ∧
      shift ((exitTime V omega).toNNReal) omega∈brownianHitEvent d U B} := measure_mono hsub
    _ = _ := by
      rw [brownian_restarted_path_event_eq d V hV x _ hM]
      apply lintegral_congr
      intro y
      exact (brownianExitLaw_apply_hitEvent d U hU y B hB).symm

end HarmonicMeasure.Heat

module

public import HarmonicMeasure.PathBoundedExhaustion
public import HarmonicMeasure.BrownianStoppedEvents

@[expose] public section


/-! Literal survival events needed to iterate the actual annular hitting
bound. The non-strict shift identity adapts Scott Armstrong's Apache-2.0
`exitTime_shift_add` proof at pinned MarkovProcess revision
2486404169c10c774164626503aba4ed7c1f0da5. It retains equality at the exit
time, so no additional strict crossing assumption is introduced. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess

theorem path_exitTime_shift_add_of_le {X : Type*} [PseudoMetricSpace X]
    (U : Set X) (ω : ContinuousPath X) (t : NNReal)
    (ht : (t : ENNReal) ≤ ContinuousPath.exitTime U ω) :
    ContinuousPath.exitTime U (ContinuousPath.shift t ω)+t=ContinuousPath.exitTime U ω := by
  apply le_antisymm
  · rw [ContinuousPath.le_exitTime_iff]
    intro v hv
    have hle := ContinuousPath.exitTime_le_of_notMem U ω v hv
    have htv : t ≤ v := ENNReal.coe_le_coe.mp (ht.trans hle)
    have hbad : ContinuousPath.shift t ω (v-t)∉U := by
      rw [ContinuousPath.shift_apply,add_tsub_cancel_of_le htv]
      exact hv
    calc
      _ ≤ ((v-t : NNReal) : ENNReal)+t :=
        add_le_add (ContinuousPath.exitTime_le_of_notMem U (ContinuousPath.shift t ω) (v-t) hbad) le_rfl
      _ = v := by rw [←ENNReal.coe_add,tsub_add_cancel_of_le htv]
  · rw [←tsub_le_iff_right,ContinuousPath.le_exitTime_iff]
    intro u hu
    have hle := ContinuousPath.exitTime_le_of_notMem U ω (t+u) hu
    rw [tsub_le_iff_right,←ENNReal.coe_add,add_comm]
    exact hle

theorem measurableSet_exit_before_hit_stopped {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (U K : Set X)
    (hU : IsOpen U) (hK : IsClosed K) :
    MeasurableSet[(ContinuousPath.isStoppingTime_exitTime U hU).measurableSpace]
      {ω : ContinuousPath X | ContinuousPath.exitTime U ω < ContinuousPath.exitTime Kᶜ ω} := by
  have h := (IsStoppingTime.measurableSet_stopping_time_le
    (ContinuousPath.isStoppingTime_exitTime Kᶜ hK.isOpen_compl)
    (ContinuousPath.isStoppingTime_exitTime U hU)).compl
  convert h using 1
  ext ω
  simp only [mem_ofPred_eq,mem_compl_iff,ContinuousPath.exitTimeTop_apply]
  exact not_le.symm

theorem disjoint_survival_future_hit {X : Type*} [PseudoMetricSpace X]
    (U V W A K : Set X) (hUW : U⊆W) (hVW : V⊆W) (hAK : A⊆K) :
    Disjoint {ω : ContinuousPath X | ContinuousPath.exitTime W ω < ContinuousPath.exitTime Kᶜ ω}
      ({ω | ContinuousPath.exitTime U ω < ContinuousPath.exitTime Kᶜ ω}∩
        (fun ω => ContinuousPath.shift ((ContinuousPath.exitTime U ω).toNNReal) ω) ⁻¹'
          {η | ContinuousPath.exitTime Aᶜ η < ContinuousPath.exitTime V η}) := by
  apply Set.disjoint_left.mpr
  intro ω hW hHit
  have hfinite : ContinuousPath.exitTime U ω < ⊤ :=
    hHit.1.trans_le le_top
  have htU : (((ContinuousPath.exitTime U ω).toNNReal : NNReal) : ENNReal)=
      ContinuousPath.exitTime U ω := ENNReal.coe_toNNReal hfinite.ne
  have hUWtime := path_exitTime_mono hUW ω
  have hKAtime := path_exitTime_mono (Set.compl_subset_compl.mpr hAK) ω
  have hAshift := path_exitTime_shift_add_of_le Aᶜ ω (ContinuousPath.exitTime U ω).toNNReal
    (by rw [htU];exact hHit.1.le.trans hKAtime)
  have hWshift := path_exitTime_shift_add_of_le W ω (ContinuousPath.exitTime U ω).toNNReal
    (by rw [htU];exact hUWtime)
  have hShift : ContinuousPath.exitTime Aᶜ (ContinuousPath.shift (ContinuousPath.exitTime U ω).toNNReal ω) <
      ContinuousPath.exitTime W (ContinuousPath.shift (ContinuousPath.exitTime U ω).toNNReal ω) :=
    hHit.2.trans_le (path_exitTime_mono hVW _)
  have hGlobal : ContinuousPath.exitTime Aᶜ
      (ContinuousPath.shift (ContinuousPath.exitTime U ω).toNNReal ω)+
        (ContinuousPath.exitTime U ω).toNNReal <
      ContinuousPath.exitTime W (ContinuousPath.shift (ContinuousPath.exitTime U ω).toNNReal ω)+
        (ContinuousPath.exitTime U ω).toNNReal :=
    (ENNReal.add_lt_add_iff_right ENNReal.coe_ne_top).mpr hShift
  rw [hAshift,hWshift] at hGlobal
  exact (not_lt_of_ge hKAtime) (hGlobal.trans hW)

end HarmonicMeasure.Approximation

module

public import MarkovProcess.Path.ExitTimeShift

@[expose] public section


/-! Literal continuous-path decomposition for hitting before or after an
exit. It reuses Scott Armstrong's Apache-2.0 MarkovProcess exit-time and
shift API at pinned revision 2486404169c10c774164626503aba4ed7c1f0da5.
No probabilistic restart or annular hitting bound is assumed here. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [PseudoMetricSpace X]

theorem first_hit_before_exit_or_after_exit (A V : Set X) (ω : ContinuousPath X)
    (hHit : ContinuousPath.exitTime Aᶜ ω < ⊤) :
    ContinuousPath.exitTime Aᶜ ω < ContinuousPath.exitTime V ω ∨
      (ContinuousPath.exitTime V ω < ⊤ ∧
       ContinuousPath.exitTime Aᶜ
         (ContinuousPath.shift ((ContinuousPath.exitTime V ω).toNNReal) ω) < ⊤) := by
  by_cases hBefore : ContinuousPath.exitTime Aᶜ ω < ContinuousPath.exitTime V ω
  · exact Or.inl hBefore
  · right
    have hOrder : ContinuousPath.exitTime V ω ≤ ContinuousPath.exitTime Aᶜ ω := le_of_not_gt hBefore
    have hFinite : ContinuousPath.exitTime V ω < ⊤ := hOrder.trans_lt hHit
    refine ⟨hFinite,?_⟩
    obtain ⟨t,ht⟩ := (ContinuousPath.exitTime_lt_top_iff Aᶜ ω).mp hHit
    have htBound := hOrder.trans (ContinuousPath.exitTime_le_of_notMem Aᶜ ω t ht)
    have hvt : (ContinuousPath.exitTime V ω).toNNReal ≤ t := by
      apply ENNReal.coe_le_coe.mp
      simpa only [ENNReal.coe_toNNReal hFinite.ne] using htBound
    have hShift : ContinuousPath.shift ((ContinuousPath.exitTime V ω).toNNReal) ω
        (t-(ContinuousPath.exitTime V ω).toNNReal)∉Aᶜ := by
      simpa only [ContinuousPath.shift_apply,add_tsub_cancel_of_le hvt] using ht
    exact (ContinuousPath.exitTime_le_of_notMem Aᶜ _ _ hShift).trans_lt ENNReal.coe_lt_top

theorem measurableSet_hit_before_exit [MeasurableSpace X] [BorelSpace X]
    (A V : Set X) (hA : IsClosed A) (hV : IsOpen V) :
    MeasurableSet {ω : ContinuousPath X |
      ContinuousPath.exitTime Aᶜ ω < ContinuousPath.exitTime V ω} :=
  measurableSet_lt (ContinuousPath.measurable_exitTime Aᶜ hA.isOpen_compl)
    (ContinuousPath.measurable_exitTime V hV)

end HarmonicMeasure.Approximation

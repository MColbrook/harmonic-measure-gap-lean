module

public import HarmonicMeasure.NeighbourhoodOscillation
public import Mathlib.Topology.Instances.Rat

@[expose] public section


/-! Rational detection is equivalent to the literal whole closed time-interval
oscillation event. Endpoint times are retained; continuity supplies a rational
witness strictly inside the interval whenever its oscillation is positive. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X]

theorem exists_rational_time_of_interval_oscillation
    (ω : ContinuousPath X) (s T t : NNReal) (ht : t∈Icc s T)
    (ε : ℝ) (hε : 0 ≤ ε) (hLarge : ε < dist (ω t) (ω T)) :
    ∃ q : ℚ,s < Real.toNNReal (q : ℝ) ∧ Real.toNNReal (q : ℝ) < T ∧
      ε < dist (ω (Real.toNNReal (q : ℝ))) (ω T) := by
  have htT : t < T := by
    by_contra h
    have heq : t=T := le_antisymm ht.2 (le_of_not_gt h)
    rw [heq,dist_self] at hLarge
    exact (not_lt_of_ge hε) hLarge
  have hCont : Continuous (fun r : ℝ => dist (ω (Real.toNNReal r)) (ω T)) :=
    (ω.continuous.comp continuous_real_toNNReal).dist continuous_const
  have hOpen : IsOpen {r : ℝ | ε < dist (ω (Real.toNNReal r)) (ω T)} :=
    isOpen_lt continuous_const hCont
  have htOpen : (t : ℝ)∈{r : ℝ | ε < dist (ω (Real.toNNReal r)) (ω T)} := by
    change ε < dist (ω (Real.toNNReal (t : ℝ))) (ω T)
    simpa only [Real.toNNReal_coe] using hLarge
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hOpen (t : ℝ) htOpen
  have htTreal : (t : ℝ) < T := by exact_mod_cast htT
  obtain ⟨q,hqt,hqBound⟩ := exists_rat_btwn
    (lt_min htTreal (lt_add_of_pos_right (t : ℝ) hδ))
  have hqnn : (Real.toNNReal (q : ℝ) : ℝ)=(q : ℝ) :=
    Real.coe_toNNReal (q : ℝ) ((t : NNReal).coe_nonneg.trans hqt.le)
  have hqLower : s < Real.toNNReal (q : ℝ) := by
    rw [←NNReal.coe_lt_coe,hqnn]
    exact (show (s : ℝ) ≤ t by exact_mod_cast ht.1).trans_lt hqt
  have hqUpper : Real.toNNReal (q : ℝ) < T := by
    rw [←NNReal.coe_lt_coe,hqnn]
    exact (lt_min_iff.mp hqBound).1
  have hqBall : (q : ℝ)∈Metric.ball (t : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hqt)]
    linarith only [(lt_min_iff.mp hqBound).2]
  exact ⟨q,hqLower,hqUpper,hBall hqBall⟩

def hitIntervalOscillationEvent (E : Set X) (k ε : ℝ) : Set (ContinuousPath X) :=
  {ω | ContinuousPath.exitTime Eᶜ ω < ⊤ ∧
    ∃ t : NNReal,t∈Icc (ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω).toNNReal
      (ContinuousPath.exitTime Eᶜ ω).toNNReal ∧
      ε < dist (ω t) (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal))}

theorem hitIntervalOscillationEvent_eq (E : Set X) (k ε : ℝ) (hε : 0 ≤ ε) :
    hitIntervalOscillationEvent E k ε=neighbourhoodOscillationEvent E k ε := by
  ext ω
  constructor
  · rintro ⟨hfin,t,ht,hLarge⟩
    obtain ⟨q,hLower,hUpper,hBig⟩ := exists_rational_time_of_interval_oscillation ω _ _ t ht ε hε hLarge
    have hτfin : ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω≠⊤ :=
      ne_top_of_le_ne_top hfin.ne (path_exitTime_mono
        (compl_subset_compl.mpr (Metric.self_subset_cthickening E)) ω)
    refine ⟨hfin,mem_iUnion.mpr ⟨q,⟨?_,?_⟩,hBig⟩⟩
    · change ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω <
        (Real.toNNReal (q : ℝ) : ENNReal)
      rw [←ENNReal.coe_toNNReal hτfin,ENNReal.coe_lt_coe]
      exact hLower
    · change (Real.toNNReal (q : ℝ) : ENNReal) < ContinuousPath.exitTime Eᶜ ω
      rw [←ENNReal.coe_toNNReal hfin.ne,ENNReal.coe_lt_coe]
      exact hUpper
  · rintro ⟨hfin,hUnion⟩
    obtain ⟨q,⟨hLower,hUpper⟩,hLarge⟩ := mem_iUnion.mp hUnion
    change ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω <
      (Real.toNNReal (q : ℝ) : ENNReal) at hLower
    change (Real.toNNReal (q : ℝ) : ENNReal) < ContinuousPath.exitTime Eᶜ ω at hUpper
    have hτfin : ContinuousPath.exitTime (Metric.cthickening k E)ᶜ ω≠⊤ :=
      (hLower.trans_le le_top).ne
    rw [←ENNReal.coe_toNNReal hτfin,ENNReal.coe_lt_coe] at hLower
    rw [←ENNReal.coe_toNNReal hfin.ne,ENNReal.coe_lt_coe] at hUpper
    exact ⟨hfin,Real.toNNReal (q : ℝ),⟨hLower.le,hUpper.le⟩,hLarge⟩

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.PathBoundedExhaustion
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section


/-! Actual hitting times of shrinking closed neighbourhoods converge to
first hitting of the closed source. The neighbourhood radii need not be
monotone. The finite-hit interval oscillation follows from path continuity. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess
variable {X : Type*} [MetricSpace X]

theorem eventually_lt_exitTime_cthickening
    (E : Set X) (hE : IsClosed E) (ω : ContinuousPath X)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (t : NNReal) (ht : (t : ENNReal) < ContinuousPath.exitTime Eᶜ ω) :
    ∀ᶠ n in atTop,(t : ENNReal) < ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω := by
  let A := ω '' Icc (0 : NNReal) t
  have hA : IsCompact A := isCompact_Icc.image ω.continuous
  have hDis : Disjoint A E := by
    apply Set.disjoint_left.mpr
    rintro x ⟨s,hs,rfl⟩ hxE
    exact (ContinuousPath.mem_of_lt_exitTime Eᶜ ω s
      ((ENNReal.coe_le_coe.mpr hs.2).trans_lt ht)) hxE
  obtain ⟨δ,hδ,hSep⟩ := hDis.exists_cthickenings hA hE
  filter_upwards [hk.eventually (gt_mem_nhds hδ)] with n hn
  apply lt_of_not_ge
  intro hLe
  obtain ⟨s,hs⟩ := (ContinuousPath.exitTime_le_iff_mem_hitsSetBy
    (Metric.cthickening (k n) E)ᶜ Metric.isClosed_cthickening.isOpen_compl t ω).mp hLe
  have hsA : ω s∈Metric.cthickening δ A :=
    Metric.self_subset_cthickening A ⟨s,⟨bot_le,s.property⟩,rfl⟩
  have hsE : ω s∈Metric.cthickening δ E :=
    Metric.cthickening_mono hn.le E (not_not.mp hs)
  exact Set.disjoint_left.mp hSep hsA hsE

theorem tendsto_exitTime_cthickening
    (E : Set X) (hE : IsClosed E) (ω : ContinuousPath X)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0)) :
    Tendsto (fun n => ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω)
      atTop (𝓝 (ContinuousPath.exitTime Eᶜ ω)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hfin : a≠⊤ := (ha.trans_le le_top).ne
    have h := eventually_lt_exitTime_cthickening E hE ω k hk a.toNNReal
      (by simpa only [ENNReal.coe_toNNReal hfin] using ha)
    simpa only [ENNReal.coe_toNNReal hfin] using h
  · intro b hb
    apply Eventually.of_forall
    intro n
    exact (path_exitTime_mono
      (compl_subset_compl.mpr (Metric.self_subset_cthickening E)) ω).trans_lt hb

theorem finite_hit_interval_oscillation_eventually_lt
    (E : Set X) (hE : IsClosed E) (ω : ContinuousPath X)
    (k : ℕ → ℝ) (hk : Tendsto k atTop (𝓝 0))
    (hfinite : ContinuousPath.exitTime Eᶜ ω≠⊤) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,∀ t∈Icc
      (ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω).toNNReal
      (ContinuousPath.exitTime Eᶜ ω).toNNReal,
      dist (ω t) (ω ((ContinuousPath.exitTime Eᶜ ω).toNNReal)) < ε := by
  let T := (ContinuousPath.exitTime Eᶜ ω).toNNReal
  let s := fun n => (ContinuousPath.exitTime (Metric.cthickening (k n) E)ᶜ ω).toNNReal
  have hTimes : Tendsto s atTop (𝓝 T) :=
    (ENNReal.tendsto_toNNReal hfinite).comp
      (tendsto_exitTime_cthickening E hE ω k hk)
  obtain ⟨δ,hδ,hCont⟩ := Metric.continuousAt_iff.mp ω.continuous.continuousAt ε hε
  filter_upwards [hTimes.eventually (Metric.ball_mem_nhds T hδ)] with n hn t ht
  apply hCont
  have hDist : dist t T ≤ dist (s n) T := by
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.2
    have hsT : (s n : ℝ) ≤ T := by exact_mod_cast ht.1.trans ht.2
    rw [NNReal.dist_eq,NNReal.dist_eq,abs_of_nonpos (sub_nonpos.mpr htT),
      abs_of_nonpos (sub_nonpos.mpr hsT)]
    have hlo : (s n : ℝ) ≤ t := by exact_mod_cast ht.1
    linarith only [hlo]
  exact hDist.trans_lt (Metric.mem_ball.mp hn)

end HarmonicMeasure.Approximation

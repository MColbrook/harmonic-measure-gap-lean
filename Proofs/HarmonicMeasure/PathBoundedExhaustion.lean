module

public import MarkovProcess.Path.ExitTimeShift
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section


/-! Actual continuous-path foundations for manuscript lines172-173:
connected-component exits equal domain exits, and every finite exit is
eventually unchanged by intersecting the domain with expanding balls.
Scott Armstrong's pinned MarkovProcess exit-time API is reused; no exit
exhaustion or bounded-domain reduction is an assumption. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation
open MarkovProcess

theorem path_exitTime_mono {X : Type*} [PseudoMetricSpace X]
    {U V : Set X} (hUV : U⊆V) (ω : ContinuousPath X) :
    ContinuousPath.exitTime U ω ≤ ContinuousPath.exitTime V ω := by
  apply (ContinuousPath.le_exitTime_iff V ω _).mpr
  intro t ht
  exact ContinuousPath.exitTime_le_of_notMem U ω t (fun h => ht (hUV h))

theorem exitTime_connectedComponentIn_eq {X : Type*} [PseudoMetricSpace X]
    (U : Set X) (ω : ContinuousPath X) :
    ContinuousPath.exitTime (connectedComponentIn U (ω 0)) ω=ContinuousPath.exitTime U ω := by
  apply le_antisymm (path_exitTime_mono (connectedComponentIn_subset U (ω 0)) ω)
  apply (ContinuousPath.le_exitTime_iff _ _ _).mpr
  intro t ht
  by_contra hnot
  have hbefore : (t : ENNReal) < ContinuousPath.exitTime U ω := lt_of_not_ge hnot
  have hset : ω '' Icc (0 : NNReal) t⊆U := by
    rintro y ⟨s,hs,rfl⟩
    exact ContinuousPath.mem_of_lt_exitTime U ω s
      ((ENNReal.coe_le_coe.mpr hs.2).trans_lt hbefore)
  have hp : IsPreconnected (ω '' Icc (0 : NNReal) t) :=
    isPreconnected_Icc.image ω ω.continuous.continuousOn
  have hzero : ω 0∈ω '' Icc (0 : NNReal) t := ⟨0,⟨le_rfl,bot_le⟩,rfl⟩
  have hsubset := hp.subset_connectedComponentIn hzero hset
  exact ht (hsubset ⟨t,⟨bot_le,le_rfl⟩,rfl⟩)

theorem exitTime_inter_expanding_ball_eventually_eq {X : Type*} [NormedAddCommGroup X]
    (U : Set X) (ω : ContinuousPath X) (hfinite : ContinuousPath.exitTime U ω < ⊤) :
    ∀ᶠ n : ℕ in atTop,
      ContinuousPath.exitTime (U∩Metric.ball (0 : X) ((n : ℝ)+1)) ω=ContinuousPath.exitTime U ω := by
  let T := (ContinuousPath.exitTime U ω).toNNReal
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : NNReal) T)).exists_bound_of_continuousOn
    (f := fun t : NNReal => ω t) ω.continuous.continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  apply le_antisymm (path_exitTime_mono inter_subset_left ω)
  apply (ContinuousPath.le_exitTime_iff _ _ _).mpr
  intro t ht
  by_contra hnot
  have hbefore : (t : ENNReal) < ContinuousPath.exitTime U ω := lt_of_not_ge hnot
  have htT : t ≤ T := by
    apply ENNReal.coe_le_coe.mp
    simpa only [T,ENNReal.coe_toNNReal hfinite.ne] using hbefore.le
  have hb : ‖ω t‖ ≤ B := hB t ⟨bot_le,htT⟩
  apply ht
  refine ⟨ContinuousPath.mem_of_lt_exitTime U ω t hbefore,?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  linarith only [hb,hN,hnR]

end HarmonicMeasure.Approximation

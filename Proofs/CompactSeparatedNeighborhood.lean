module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic

@[expose] public section


/-! A genuinely separated open neighborhood of a compact core. Its
separation radius is derived by minimizing distance on two compact sets;
no positive-distance premise is assumed. -/
noncomputable section
open Filter Set Metric
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000

theorem compact_core_separated_neighborhood {E : Type*} [NormedAddCommGroup E]
    (A K : Set E) (hA : IsCompact A) (hK : IsCompact K) (hDis : Disjoint A K)
    (hCore : A⊆closedBall (0 : E) 1) :
    ∃ δ : ℝ,0<δ ∧ ∃ U : Set E,IsOpen U ∧ A⊆U ∧ U⊆ball (0 : E) (11/8) ∧
      ∀ x∈U,∀ y∈K,2*δ≤‖x-y‖ := by
  by_cases hAe : A=∅
  · refine ⟨1/16,by norm_num,∅,isOpen_empty,by simp [hAe],empty_subset _,?_⟩
    simp
  by_cases hKe : K=∅
  · refine ⟨1/16,by norm_num,ball 0 (5/4),isOpen_ball,?_,ball_subset_ball (by norm_num),?_⟩
    · exact fun x hx => closedBall_subset_ball (by norm_num) (hCore hx)
    · simp [hKe]
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr hAe
  obtain ⟨k,hk⟩ := Set.nonempty_iff_ne_empty.mpr hKe
  obtain ⟨p,hp,hMin⟩ := (hA.prod hK).exists_isMinOn ⟨(a,k),ha,hk⟩
    (continuous_fst.dist continuous_snd).continuousOn
  let r : ℝ := dist p.1 p.2
  have hr : 0<r := dist_pos.mpr (by
    intro he
    apply (Set.disjoint_left.mp hDis) hp.1
    simpa only [he] using hp.2)
  let δ : ℝ := min (1/16) (r/8)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ16 : δ≤1/16 := min_le_left _ _
  have hδr : δ≤r/8 := min_le_right _ _
  let U : Set E := ⋃ q : A,ball (q : E) δ
  refine ⟨δ,hδ,U,isOpen_iUnion (fun _ => isOpen_ball),?_,?_,?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hδ⟩
  · intro x hx
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx
    have hq : ‖(q : E)‖≤1 := by
      simpa only [mem_closedBall,dist_zero_right] using hCore q.property
    have ht : ‖x‖≤dist x q+‖(q : E)‖ := by
      simpa only [dist_zero_right] using dist_triangle x (q : E) 0
    rw [mem_ball,dist_zero_right]
    have hxqd : dist x q<δ := hxq
    linarith
  · intro x hx y hy
    obtain ⟨q,hxq⟩ := mem_iUnion.mp hx
    have hmin : r≤dist (q : E) y := by
      exact hMin (show ((q : E),y)∈A ×ˢ K from ⟨q.property,hy⟩)
    have ht := dist_triangle (q : E) x y
    have hqx : dist (q : E) x<δ := by
      change dist x (q : E)<δ at hxq
      rwa [dist_comm] at hxq
    by_contra hNo
    have hxy : dist x y<2*δ := by
      rw [dist_eq_norm]
      exact lt_of_not_ge hNo
    nlinarith

end HarmonicMeasure.Annular

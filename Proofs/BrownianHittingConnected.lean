module

public import BrownianHittingHarnack
public import Mathlib.Topology.Connected.Clopen

@[expose] public section


/-! Genuine strong-minimum propagation for literal Borel hitting functions
on any preconnected subset of their actual open domain. Local Harnack makes
the actual zero set relatively open; actual continuity makes it relatively
closed. No connected-component absolute continuity or positivity is assumed.
-/

noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology

namespace HarmonicMeasure.Heat

theorem hittingProbability_zero_on_preconnected (d : ℕ) (hd : 3≤d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (C : Set (Ambient d)) (hC : IsPreconnected C) (hCU : C⊆U)
    (x : Ambient d) (hx : x∈C) (hzero : hittingProbability d U hU A x=0) :
    ∀ y∈C,hittingProbability d U hU A y=0 := by
  let : PreconnectedSpace C := Subtype.preconnectedSpace hC
  let f := hittingProbability d U hU A
  let Z : Set C := {z | f z=0}
  have hc : Continuous (fun z : C => f z) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((hittingProbability_contDiffOn d hd U hU A hA).continuousOn.mono hCU)
  have hClosed : IsClosed Z := isClosed_eq hc continuous_const
  have hOpen : IsOpen Z := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hU (z : Ambient d) (hCU z.2)
    have hsub : ball (z : Ambient d) (4*(δ/4))⊆U := by
      simpa only [show 4*(δ/4)=δ by ring] using hball
    have hn : (Subtype.val ⁻¹' ball (z : Ambient d) (δ/8) : Set C)∈𝓝 z :=
      (isOpen_ball.preimage continuous_subtype_val).mem_nhds (mem_ball_self (by positivity))
    apply mem_of_superset hn
    intro y hy
    have hh := hittingProbability_point_le_center d hd U hU A hA z (δ/4) (by positivity) hsub y
      (mem_closedBall.mpr (by
        have ht : dist (y : Ambient d) (z : Ambient d)<δ/8 := hy
        exact ht.le.trans_eq (by ring)))
    change f y≤(4 : ℝ)^d*f z at hh
    rw [hz,mul_zero] at hh
    exact le_antisymm hh (hittingProbability_bounds d U hU A y).1
  have he : Z=univ := (show IsClopen Z from ⟨hClosed,hOpen⟩).eq_univ ⟨⟨x,hx⟩,hzero⟩
  intro y hy
  have hm : (⟨y,hy⟩ : C)∈Z := by rw [he];trivial
  exact hm

theorem hittingProbability_pos_on_preconnected (d : ℕ) (hd : 3≤d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (C : Set (Ambient d)) (hC : IsPreconnected C) (hCU : C⊆U)
    (x : Ambient d) (hx : x∈C) (hpos : 0<hittingProbability d U hU A x) :
    ∀ y∈C,0<hittingProbability d U hU A y := by
  intro y hy
  by_contra hn
  have hy0 : hittingProbability d U hU A y=0 :=
    le_antisymm (le_of_not_gt hn) (hittingProbability_bounds d U hU A y).1
  have hx0 := hittingProbability_zero_on_preconnected d hd U hU A hA C hC hCU y hy hy0 x hx
  exact (ne_of_gt hpos) hx0

end HarmonicMeasure.Heat

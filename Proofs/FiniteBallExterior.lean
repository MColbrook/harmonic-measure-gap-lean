module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

@[expose] public section


/-! Finite disjoint-ball exterior connectivity. The initial path-connectedness
of a finite-centre complement reuses Sebastien Gouezel's Mathlib theorem
(Set.Countable.isPathConnected_compl_of_one_lt_rank), Apache-2.0. -/
noncomputable section
open Set Metric
open scoped Topology
namespace HarmonicMeasure.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radialPush (c : E) (r : ℝ) (x : E) : E :=
  c + max 1 (r / ‖x-c‖) • (x-c)

theorem radialPush_eq_self {c x : E} {r : ℝ} (hx : r≤‖x-c‖) :
    radialPush c r x=x := by
  by_cases hn : ‖x-c‖=0
  · have hxc : x=c := sub_eq_zero.mp (norm_eq_zero.mp hn)
    subst x
    simp [radialPush]
  · have hp : 0<‖x-c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    simp [radialPush,max_eq_left ((div_le_one hp).2 hx)]

theorem radialPush_norm {c x : E} {r : ℝ} (hr : 0<r) (hx : x≠c)
    (hi : ‖x-c‖≤r) : ‖radialPush c r x-c‖=r := by
  have hn : 0<‖x-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [radialPush,add_sub_cancel_left,max_eq_right ((one_le_div hn).2 hi),
    norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hr hn)]
  exact div_mul_cancel₀ r (ne_of_gt hn)

theorem radialPush_not_mem_ball {c x : E} {r : ℝ} (hr : 0<r) (hx : x≠c) :
    radialPush c r x ∉ ball c r := by
  by_cases hi : r≤‖x-c‖
  · rw [radialPush_eq_self hi,mem_ball,dist_eq_norm]
    exact not_lt.mpr hi
  · rw [mem_ball,dist_eq_norm,radialPush_norm hr hx (le_of_not_ge hi)]
    exact lt_irrefl _

theorem continuousOn_radialPush (c : E) (r : ℝ) :
    ContinuousOn (radialPush c r) {c}ᶜ := by
  intro x hx
  have hn : ‖x-c‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have h : ContinuousAt (radialPush c r) x := by
    unfold radialPush
    exact continuousAt_const.add ((continuousAt_const.max
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const).norm hn)).smul
      (continuousAt_id.sub continuousAt_const))
  exact h.continuousWithinAt


variable {I : Type*} [Fintype I] [DecidableEq I]

def ballExteriorCore (c : I→E) (r : I→ℝ) (s : Finset I) : Set E :=
  {x | (∀i,x≠c i) ∧ ∀i∈s,x∉ball (c i) (r i)}

theorem radialPush_preserves_ball_complement {ci cj x : E} {ri rj : ℝ}
    (hr : 0<ri) (hx : x≠ci)
    (hDisj : Disjoint (closedBall ci ri) (closedBall cj rj))
    (hOutside : x∉ball cj rj) : radialPush ci ri x∉ball cj rj := by
  by_cases hi : ri≤‖x-ci‖
  · rwa [radialPush_eq_self hi]
  · have hp : radialPush ci ri x∈closedBall ci ri := by
      rw [mem_closedBall,dist_eq_norm,radialPush_norm hr hx (le_of_not_ge hi)]
    intro hj
    exact Set.disjoint_left.mp hDisj hp (ball_subset_closedBall hj)

theorem radialPush_preserves_centres (c : I→E) (r : I→ℝ)
    (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) (i : I) {x : E} (hx : ∀j,x≠c j) :
    ∀j,radialPush (c i) (r i) x≠c j := by
  intro j hj
  by_cases hi : r i≤‖x-c i‖
  · rw [radialPush_eq_self hi] at hj
    exact hx j hj
  · by_cases hij : i=j
    · subst j
      have hp := radialPush_not_mem_ball (hr i) (hx i)
      rw [hj] at hp
      exact hp (mem_ball_self (hr i))
    · have hp : radialPush (c i) (r i) x∈closedBall (c i) (r i) := by
        rw [mem_closedBall,dist_eq_norm,radialPush_norm (hr i) (hx i) (le_of_not_ge hi)]
      rw [hj] at hp
      exact Set.disjoint_left.mp (hDisj hij) hp (mem_closedBall_self (le_of_lt (hr j)))

theorem radialPush_image_core (c : I→E) (r : I→ℝ)
    (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) (s : Finset I) (i : I) :
    radialPush (c i) (r i) '' ballExteriorCore c r s =
      ballExteriorCore c r (insert i s) := by
  classical
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨radialPush_preserves_centres c r hr hDisj i hx.1,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hjs
    · exact radialPush_not_mem_ball (hr j) (hx.1 j)
    · by_cases hij : i=j
      · subst j
        exact radialPush_not_mem_ball (hr i) (hx.1 i)
      · exact radialPush_preserves_ball_complement (hr i) (hx.1 i) (hDisj hij) (hx.2 j hjs)
  · intro hy
    have hOutside : y∉ball (c i) (r i) := hy.2 i (Finset.mem_insert_self _ _)
    have hNorm : r i≤‖y-c i‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hOutside
    exact ⟨y,⟨hy.1,fun j hj=>hy.2 j (Finset.mem_insert_of_mem hj)⟩,
      radialPush_eq_self hNorm⟩

theorem isPathConnected_ballExteriorCore (hRank : 1<Module.rank ℝ E)
    (c : I→E) (r : I→ℝ) (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) (s : Finset I) :
    IsPathConnected (ballExteriorCore c r s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := (Set.finite_range c).countable.isPathConnected_compl_of_one_lt_rank hRank
    convert h using 1
    ext x
    simp [ballExteriorCore,eq_comm]
  | @insert i s hi ih =>
    have hCont : ContinuousOn (radialPush (c i) (r i)) (ballExteriorCore c r s) :=
      (continuousOn_radialPush (c i) (r i)).mono (fun x hx=>hx.1 i)
    have h := ih.image' hCont
    rwa [radialPush_image_core c r hr hDisj s i] at h

theorem isPathConnected_compl_iUnion_ball (hRank : 1<Module.rank ℝ E)
    (c : I→E) (r : I→ℝ) (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) :
    IsPathConnected (⋃i,ball (c i) (r i))ᶜ := by
  classical
  have h := isPathConnected_ballExteriorCore hRank c r hr hDisj Finset.univ
  have hEq : ballExteriorCore c r Finset.univ = (⋃i,ball (c i) (r i))ᶜ := by
    ext x
    simp only [ballExteriorCore,mem_ofPred_eq,Finset.mem_univ,forall_const,
      mem_compl_iff,mem_iUnion,not_exists]
    constructor
    · exact fun hx=>hx.2
    · intro hx
      refine ⟨?_,hx⟩
      intro i hxi
      exact hx i (hxi ▸ mem_ball_self (hr i))
  rwa [hEq] at h


theorem isPathConnected_euclidean_compl_iUnion_ball (d : ℕ) (hd : 2≤d)
    (c : I→EuclideanSpace ℝ (Fin d)) (r : I→ℝ) (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) :
    IsPathConnected (⋃i,ball (c i) (r i))ᶜ := by
  apply isPathConnected_compl_iUnion_ball _ c r hr hDisj
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  exact_mod_cast (show 1<d by omega)


theorem joinedIn_compl_of_disjoint_ball_cover (hRank : 1<Module.rank ℝ E)
    (c : I→E) (r : I→ℝ) (hr : ∀i,0<r i)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i))
      (closedBall (c j) (r j)))) {K : Set E} (hK : K⊆⋃i,ball (c i) (r i))
    {x y : E} (hx : x∉⋃i,ball (c i) (r i)) (hy : y∉⋃i,ball (c i) (r i)) :
    JoinedIn Kᶜ x y := by
  exact ((isPathConnected_compl_iUnion_ball hRank c r hr hDisj).joinedIn x hx y hy).mono
    (compl_subset_compl.mpr hK)

end HarmonicMeasure.Geometry

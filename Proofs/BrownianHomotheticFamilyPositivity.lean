module

public import UniformHomotheticKilledDomination
public import BrownianHittingConnected
public import BrownianCanonicalPositivity
public import FiniteBallExterior
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section


/-! Positive canonical mass of every isolated homothetic copy in a finite
separated ball family. All positivity comes from the actual killed-hit lower
bound, connected exterior Harnack propagation and exact ordinary-sphere
averaging. No cylinder-mass or measure-comparison positivity is assumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
variable {I : Type*} [Fintype I]

theorem canonicalProbability_positive_on_homothetic_family (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0)
    (E : Set (Ambient d)) (hE : IsCompact E) (hEcap : newtonianCapacityOn d E≠0)
    (c : I→Ambient d) (r : I→NNReal) (hr : ∀ i,r i≠0)
    (hDisj : Pairwise (fun i j=>Disjoint (closedBall (c i) (r i : ℝ)) (closedBall (c j) (r j : ℝ))))
    (hInside : ∀ i,closedBall (c i) (r i : ℝ)⊆closedBall (0 : Ambient d) 1)
    (hCover : E⊆⋃ i : I,ball (c i) (r i : ℝ))
    (hLE : ∀ i,(positiveHomothety d (c i) (r i) (hr i)) '' K⊆E)
    (hLocal : ∀ i,E∩ball (c i) (2*(r i : ℝ))⊆(positiveHomothety d (c i) (r i) (hr i)) '' K) :
    ∀ i,0<(canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)).real
      ((positiveHomothety d (c i) (r i) (hr i)) '' K) := by
  classical
  let : NeZero d := ⟨by omega⟩
  let C := (⋃ i : I,ball (c i) (r i : ℝ))ᶜ
  have hC : IsPreconnected C :=
    (Geometry.isPathConnected_euclidean_compl_iUnion_ball d (by omega) c (fun i=>(r i : ℝ))
      (fun i=>NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hr i))) hDisj).isConnected.isPreconnected
  have hCU : C⊆Eᶜ := fun x hx hxE=>hx (hCover hxE)
  have hSphereC : sphere (0 : Ambient d) 2⊆C := by
    intro x hx hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    have hb := mem_closedBall_zero_iff.mp (hInside i (ball_subset_closedBall hi))
    have he : ‖x‖=2 := by simpa only [dist_zero_right] using mem_sphere.mp hx
    linarith
  have hEball : E⊆ball (0 : Ambient d) 2 := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
    have hb := mem_closedBall_zero_iff.mp (hInside i (ball_subset_closedBall hi))
    exact mem_ball_zero_iff.mpr (by linarith)
  obtain ⟨η,hη,_hη1,hLower⟩ := exists_uniform_homothetic_killed_lower d hd K hK hHalf hcap
  obtain ⟨B,_hB,hDom⟩ := exists_uniform_homothetic_killed_domination d hd K hK hHalf hcap
  intro i
  let L := (positiveHomothety d (c i) (r i) (hr i)) '' K
  have hL : IsCompact L := hK.image (positiveHomothety d (c i) (r i) (hr i)).continuous
  obtain ⟨x,hxS⟩ : (sphere (c i) (r i : ℝ)).Nonempty := NormedSpace.sphere_nonempty.mpr (r i).coe_nonneg
  have hxC : x∈C := by
    intro hu
    obtain ⟨j,hj⟩ := mem_iUnion.mp hu
    by_cases hji : j=i
    · subst j
      have hb := mem_ball.mp hj
      rw [mem_sphere.mp hxS] at hb
      exact lt_irrefl _ hb
    · exact Set.disjoint_left.mp (hDisj (fun hij=>hji hij.symm)) (sphere_subset_closedBall hxS) (ball_subset_closedBall hj)
  have hpos : 0<hittingProbability d Eᶜ hE.isClosed.isOpen_compl L x := by
    apply hη.trans_le
    exact (hLower (c i) (r i) (hr i) x hxS).trans
      (hDom (c i) (r i) (hr i) E hE (hLE i) (hLocal i) L hL.isClosed.measurableSet le_rfl x hxS).1
  apply canonicalProbability_positive_of_sphere_hits d hd E hE hEcap 0 (by norm_num : (0 : ℝ)<2) hEball L hL.isClosed.measurableSet
  intro y hy
  exact hittingProbability_pos_on_preconnected d hd Eᶜ hE.isClosed.isOpen_compl L hL.isClosed.measurableSet
    C hC hCU x hxC hpos y (hSphereC hy)

end HarmonicMeasure.Heat

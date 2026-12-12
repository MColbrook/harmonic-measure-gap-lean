module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic

@[expose] public section


/-! Uniform comparison on a compact connected carrier from genuine local
Harnack comparisons. This is purely topological: it inserts no global
comparison or positivity conclusion among its premises. -/
noncomputable section
open Filter Set
open scoped Topology
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {X J : Type*} [TopologicalSpace X] [PreconnectedSpace X]

theorem global_point_comparison_of_local (f : J → X → ℝ)
    (hLocal : ∀ x : X,∃ U : Set X,IsOpen U ∧ x∈U ∧ ∃ C : ℝ,1≤C ∧
      ∀ y∈U,∀ j : J,f j y≤C*f j x ∧ f j x≤C*f j y) (x₀ : X) :
    ∀ x : X,∃ C : ℝ,1≤C ∧ ∀ j : J,f j x≤C*f j x₀ ∧ f j x₀≤C*f j x := by
  let P : Set X := {x | ∃ C : ℝ,1≤C ∧ ∀ j : J,f j x≤C*f j x₀ ∧ f j x₀≤C*f j x}
  have hCompose (x y : X) (C D : ℝ) (hC : 1≤C) (hD : 1≤D)
      (hxy : ∀ j,f j y≤C*f j x ∧ f j x≤C*f j y)
      (hx : ∀ j,f j x≤D*f j x₀ ∧ f j x₀≤D*f j x) :
      y∈P := by
    refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
    intro j
    constructor
    · calc
        f j y≤C*f j x := (hxy j).1
        _≤C*(D*f j x₀) := mul_le_mul_of_nonneg_left (hx j).1 (by linarith)
        _=(C*D)*f j x₀ := by ring
    · calc
        f j x₀≤D*f j x := (hx j).2
        _≤D*(C*f j y) := mul_le_mul_of_nonneg_left (hxy j).2 (by linarith)
        _=(C*D)*f j y := by ring
  have hOpen : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨D,hD,hxAll⟩ := hx
    obtain ⟨U,hU,hxU,C,hC,hAll⟩ := hLocal x
    exact Filter.mem_of_superset (hU.mem_nhds hxU) (fun y hy => hCompose x y C D hC hD (hAll y hy) hxAll)
  have hClosed : IsClosed P := by
    rw [←isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U,hU,hxU,C,hC,hAll⟩ := hLocal x
    apply Filter.mem_of_superset (hU.mem_nhds hxU)
    intro y hy hyP
    obtain ⟨D,hD,hyAll⟩ := hyP
    exact hx (hCompose y x C D hC hD (fun j => ⟨(hAll y hy j).2,(hAll y hy j).1⟩) hyAll)
  have hP : P=Set.univ := (show IsClopen P from ⟨hClosed,hOpen⟩).eq_univ
    ⟨x₀,⟨1,le_rfl,fun _ => by simp⟩⟩
  intro x
  change x∈P
  rw [hP]
  exact Set.mem_univ x

theorem uniform_compact_comparison_of_local [CompactSpace X] [Nonempty X]
    (f : J → X → ℝ) (hNonneg : ∀ j x,0≤f j x)
    (hLocal : ∀ x : X,∃ U : Set X,IsOpen U ∧ x∈U ∧ ∃ C : ℝ,1≤C ∧
      ∀ y∈U,∀ j : J,f j y≤C*f j x ∧ f j x≤C*f j y) :
    ∃ D : ℝ,1≤D ∧ ∀ j : J,∀ x y : X,f j x≤D*f j y := by
  classical
  let x₀ : X := Classical.choice inferInstance
  have hGlobal := global_point_comparison_of_local f hLocal x₀
  have hCover : ∀ x : X,∃ U : Set X,IsOpen U ∧ x∈U ∧ ∃ C : ℝ,1≤C ∧
      ∀ y∈U,∀ j : J,f j y≤C*f j x₀ ∧ f j x₀≤C*f j y := by
    intro x
    obtain ⟨D,hD,hDAll⟩ := hGlobal x
    obtain ⟨U,hU,hxU,C,hC,hAll⟩ := hLocal x
    refine ⟨U,hU,hxU,C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
    intro y hy j
    constructor
    · calc
        f j y≤C*f j x := (hAll y hy j).1
        _≤C*(D*f j x₀) := mul_le_mul_of_nonneg_left (hDAll j).1 (by linarith)
        _=(C*D)*f j x₀ := by ring
    · calc
        f j x₀≤D*f j x := (hDAll j).2
        _≤D*(C*f j y) := mul_le_mul_of_nonneg_left (hAll y hy j).2 (by linarith)
        _=(C*D)*f j y := by ring
  choose U hU hMem C hC hAll using hCover
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => mem_iUnion.mpr ⟨x,hMem x⟩)
  let D : ℝ := 1+∑ x∈s,C x
  have hSum : 0≤∑ x∈s,C x := Finset.sum_nonneg (fun x _ => (hC x).trans' (by norm_num))
  have hD : 1≤D := by dsimp only [D];linarith
  have hBase (x : X) (j : J) : f j x≤D*f j x₀ ∧ f j x₀≤D*f j x := by
    obtain ⟨y,hys,hxy⟩ := mem_iUnion₂.mp (hs (Set.mem_univ x))
    have hCD : C y≤D := by
      have h := Finset.single_le_sum (fun z _ => (hC z).trans' (by norm_num : (0 : ℝ)≤1)) hys
      dsimp only [D]
      linarith
    constructor
    · exact (hAll y x hxy j).1.trans (mul_le_mul_of_nonneg_right hCD (hNonneg j x₀))
    · exact (hAll y x hxy j).2.trans (mul_le_mul_of_nonneg_right hCD (hNonneg j x))
  refine ⟨D*D,one_le_mul_of_one_le_of_one_le hD hD,?_⟩
  intro j x y
  calc
    f j x≤D*f j x₀ := (hBase x j).1
    _≤D*(D*f j y) := mul_le_mul_of_nonneg_left (hBase y j).2 (by linarith)
    _=(D*D)*f j y := by ring

end HarmonicMeasure.Annular

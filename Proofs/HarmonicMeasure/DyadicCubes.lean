module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section


/-! Literal half-open Euclidean dyadic cubes for the capacity-rich-scale
construction. Every coordinate is indexed by floor(2^j*x_i); boundary points
are assigned to the half-open cube and are never dropped. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal
namespace HarmonicMeasure.Approximation
abbrev GridSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def dyadicIndex (d j : ℕ) (x : GridSpace d) : Fin d → ℤ :=
  fun i => Int.floor ((2 : ℝ)^j*x i)

def dyadicCube (d j : ℕ) (a : Fin d → ℤ) : Set (GridSpace d) :=
  dyadicIndex d j ⁻¹' {a}

 theorem measurable_dyadicIndex (d j : ℕ) : Measurable (dyadicIndex d j) := by
  apply Measurable.of_eval
  intro i
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.const_mul ((2 : ℝ)^j)).floor

 theorem measurableSet_dyadicCube (d j : ℕ) (a : Fin d → ℤ) :
    MeasurableSet (dyadicCube d j a) :=
  (measurable_dyadicIndex d j) (measurableSet_singleton a)

 theorem mem_dyadicCube_iff (d j : ℕ) (a : Fin d → ℤ) (x : GridSpace d) :
    x∈dyadicCube d j a ↔
      ∀ i,(a i : ℝ)/(2 : ℝ)^j≤x i ∧ x i<((a i : ℝ)+1)/(2 : ℝ)^j := by
  have hp : (0 : ℝ)<2^j := by positivity
  change dyadicIndex d j x=a ↔ _
  rw [funext_iff]
  simp only [dyadicIndex,Int.floor_eq_iff,div_le_iff₀ hp,lt_div_iff₀ hp]
  constructor <;>intro h i <;> simpa only [mul_comm] using h i

 theorem mem_own_dyadicCube (d j : ℕ) (x : GridSpace d) :
    x∈dyadicCube d j (dyadicIndex d j x) := rfl

 theorem dyadicCube_disjoint (d j : ℕ) : Pairwise (Disjoint on (dyadicCube d j)) := by
  intro a b hab
  change Disjoint (dyadicCube d j a) (dyadicCube d j b)
  rw [Set.disjoint_left]
  intro x hxa hxb
  exact hab (hxa.symm.trans hxb)

 theorem iUnion_dyadicCube (d j : ℕ) : (⋃ a,dyadicCube d j a)=univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨dyadicIndex d j x,rfl⟩

 theorem dyadicIndex_parent (d j : ℕ) (x : GridSpace d) (i : Fin d) :
    dyadicIndex d (j+1) x i/2=dyadicIndex d j x i := by
  unfold dyadicIndex
  rw [pow_succ]
  convert Int.mul_natCast_floor_div_cancel (R := ℝ) (by norm_num : (2 : ℕ)≠0)
    ((2 : ℝ)^j*x i) using 1 <;>congr 1 <;>ring

 theorem dyadicCube_subset_parent (d j : ℕ) (a : Fin d → ℤ) :
    dyadicCube d (j+1) a⊆dyadicCube d j (fun i => a i/2) := by
  intro x hx
  change dyadicIndex d j x=(fun i => a i/2)
  funext i
  rw [←dyadicIndex_parent d j x i]
  exact congrArg (fun b : Fin d → ℤ => b i/2) hx

 theorem dyadicCube_coordinate_dist (d j : ℕ) (a : Fin d → ℤ)
    {x y : GridSpace d} (hx : x∈dyadicCube d j a) (hy : y∈dyadicCube d j a)
    (i : Fin d) : |x i-y i|≤(2 : ℝ)^(-((j : ℤ))) := by
  have hxi := (mem_dyadicCube_iff d j a x).mp hx i
  have hyi := (mem_dyadicCube_iff d j a y).mp hy i
  have hp : (0 : ℝ)<2^j := by positivity
  rw [zpow_neg,zpow_natCast,abs_le]
  simp only [add_div,one_div] at hxi hyi
  constructor <;>linarith [hxi.1,hxi.2,hyi.1,hyi.2]

 theorem dyadicCube_dist (d j : ℕ) (a : Fin d → ℤ)
    {x y : GridSpace d} (hx : x∈dyadicCube d j a) (hy : y∈dyadicCube d j a) :
    dist x y≤Real.sqrt d*(2 : ℝ)^(-((j : ℤ))) := by
  let r : ℝ := (2 : ℝ)^(-((j : ℤ)))
  have hr : 0≤r := by positivity
  have hs : ‖x-y‖^2≤(d : ℝ)*r^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d,r^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := dyadicCube_coordinate_dist d j a hx hy i
        change |x i-y i|≤r at hb
        simpa only [PiLp.sub_apply,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = (d : ℝ)*r^2 := by simp
  have hroot : 0≤Real.sqrt d*r := mul_nonneg (Real.sqrt_nonneg _) hr
  have hsq : (Real.sqrt d*r)^2=(d : ℝ)*r^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [dist_eq_norm]
  change ‖x-y‖≤Real.sqrt d*r
  nlinarith [norm_nonneg (x-y)]

end HarmonicMeasure.Approximation

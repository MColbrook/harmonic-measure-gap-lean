module

public import HarmonicMeasure.DyadicChildren
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

@[expose] public section


/-! Actual global probability control for small dyadic child masses.
The bad event is the literal comparison of the two consecutive cube masses
at the point, and the bound is 2^d times the relative threshold. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal
namespace HarmonicMeasure.Approximation

def dyadicMass (d j : ℕ) (μ : Measure (GridSpace d)) (x : GridSpace d) : ℝ≥0∞ :=
  μ (dyadicCube d j (dyadicIndex d j x))

def dyadicBadStep (d j : ℕ) (μ : Measure (GridSpace d)) (β : ℝ≥0∞) : Set (GridSpace d) :=
  ⋃ a : Fin d → ℤ,⋃ e : Fin d → Fin 2,
    if μ (dyadicCube d (j+1) (dyadicChild a e))<β*μ (dyadicCube d j a)
    then dyadicCube d (j+1) (dyadicChild a e) else ∅

 theorem measurable_dyadicMass (d j : ℕ) (μ : Measure (GridSpace d)) :
    Measurable (dyadicMass d j μ) :=
  (measurable_of_countable (fun a : Fin d → ℤ => μ (dyadicCube d j a))).comp
    (measurable_dyadicIndex d j)

 theorem mem_dyadicBadStep_iff (d j : ℕ) (μ : Measure (GridSpace d)) (β : ℝ≥0∞)
    (x : GridSpace d) : x∈dyadicBadStep d j μ β ↔ dyadicMass d (j+1) μ x<β*dyadicMass d j μ x := by
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp ha
    split_ifs at he with hsmall
    · have hp : x∈dyadicCube d j a := dyadicCube_child_subset d j a e he
      change dyadicIndex d (j+1) x=dyadicChild a e at he
      change dyadicIndex d j x=a at hp
      simpa only [dyadicMass,he,hp] using hsmall
    · exact False.elim he
  · intro hx
    obtain ⟨e,he⟩ := exists_dyadicIndex_child d j x
    refine Set.mem_iUnion.mpr ⟨dyadicIndex d j x,Set.mem_iUnion.mpr ⟨e,?_⟩⟩
    have hsmall : μ (dyadicCube d (j+1) (dyadicChild (dyadicIndex d j x) e))<
        β*μ (dyadicCube d j (dyadicIndex d j x)) := by
      simpa only [dyadicMass,he] using hx
    rw [ite_eq_left hsmall]
    exact he

 theorem measurableSet_dyadicBadStep (d j : ℕ) (μ : Measure (GridSpace d)) (β : ℝ≥0∞) :
    MeasurableSet (dyadicBadStep d j μ β) := by
  have heq : dyadicBadStep d j μ β={x | dyadicMass d (j+1) μ x<β*dyadicMass d j μ x} :=
    Set.ext (mem_dyadicBadStep_iff d j μ β)
  rw [heq]
  exact measurableSet_lt (measurable_dyadicMass d (j+1) μ)
    (measurable_const.mul (measurable_dyadicMass d j μ))

 theorem tsum_measure_dyadicCubes (d j : ℕ) (μ : Measure (GridSpace d)) :
    (∑' a : Fin d → ℤ,μ (dyadicCube d j a))=μ univ := by
  rw [←measure_iUnion (dyadicCube_disjoint d j) (measurableSet_dyadicCube d j),iUnion_dyadicCube]

 theorem measure_dyadicBadStep_le (d j : ℕ) (μ : Measure (GridSpace d)) (β : ℝ≥0∞) :
    μ (dyadicBadStep d j μ β)≤(2 : ℝ≥0∞)^d*β*μ univ := by
  calc
    _ ≤ ∑' a : Fin d → ℤ,μ (⋃ e : Fin d → Fin 2,
        if μ (dyadicCube d (j+1) (dyadicChild a e))<β*μ (dyadicCube d j a)
        then dyadicCube d (j+1) (dyadicChild a e) else ∅) := measure_iUnion_le _
    _ ≤ ∑' a : Fin d → ℤ,(2 : ℝ≥0∞)^d*β*μ (dyadicCube d j a) :=
      ENNReal.tsum_le_tsum (fun a => measure_small_dyadic_children_le d j a μ β)
    _ = _ := by rw [ENNReal.tsum_mul_left,tsum_measure_dyadicCubes]

end HarmonicMeasure.Approximation

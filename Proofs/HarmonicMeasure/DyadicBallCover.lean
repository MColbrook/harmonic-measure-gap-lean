module

public import HarmonicMeasure.DyadicCubes
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section


/-! Actual bounded-cardinality dyadic covers of Euclidean balls. If 2^k*r<=1,
the closed ball intersects only labels within two coordinate steps of its
centre's label. The resulting 5^d bound is derived, not a covering premise. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Approximation

def dyadicNeighbourLabels {d : ℕ} (a : Fin d → ℤ) : Set (Fin d → ℤ) :=
  {b | ∀ i,a i-2≤b i ∧ b i≤a i+2}

 theorem dyadicNeighbourLabels_finite {d : ℕ} (a : Fin d → ℤ) : (dyadicNeighbourLabels a).Finite :=
  Set.Finite.pi' (fun i => Set.finite_Icc (a i-2) (a i+2))

 theorem dyadicNeighbourLabels_card_le {d : ℕ} (a : Fin d → ℤ) :
    Nat.card (dyadicNeighbourLabels a)≤5^d := by
  let f : dyadicNeighbourLabels a → (Fin d → Fin 5) := fun b i =>
    ⟨(b.1 i-a i+2).toNat,by have hl := (b.2 i).1;have hu := (b.2 i).2;omega⟩
  have hf : Injective f := by
    intro b c hbc
    apply Subtype.ext
    funext i
    have hi := congrArg Fin.val (congrFun hbc i)
    have hb := (b.2 i).1
    have hc := (c.2 i).1
    change (b.1 i-a i+2).toNat=(c.1 i-a i+2).toNat at hi
    omega
  calc
    Nat.card (dyadicNeighbourLabels a)≤Nat.card (Fin d → Fin 5) := Nat.card_le_card_of_injective f hf
    _ = _ := by simp [Nat.card_eq_fintype_card]

 theorem dyadicIndex_mem_neighbourLabels (d k : ℕ) {x y : GridSpace d} {r : ℝ}
    (hy : y∈Metric.closedBall x r) (hmesh : (2 : ℝ)^k*r≤1) :
    dyadicIndex d k y∈dyadicNeighbourLabels (dyadicIndex d k x) := by
  intro i
  have hyx : ‖y-x‖≤r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
  have hcoord : |y i-x i|≤r := by
    have hh := PiLp.norm_apply_le (y-x) i
    simp only [PiLp.sub_apply,Real.norm_eq_abs] at hh
    exact hh.trans hyx
  have hp : (0 : ℝ)<2^k := by positivity
  have hdelta : |(2 : ℝ)^k*y i-(2 : ℝ)^k*x i|≤1 := by
    calc
      _ = (2 : ℝ)^k*|y i-x i| := by rw [←mul_sub,abs_mul,abs_of_pos hp]
      _ ≤ (2 : ℝ)^k*r := mul_le_mul_of_nonneg_left hcoord hp.le
      _ ≤ _ := hmesh
  have hd := abs_le.mp hdelta
  have hxlo := Int.floor_le ((2 : ℝ)^k*x i)
  have hxhi := Int.lt_floor_add_one ((2 : ℝ)^k*x i)
  have hylo := Int.floor_le ((2 : ℝ)^k*y i)
  have hyhi := Int.lt_floor_add_one ((2 : ℝ)^k*y i)
  change Int.floor ((2 : ℝ)^k*x i)-2≤Int.floor ((2 : ℝ)^k*y i) ∧
    Int.floor ((2 : ℝ)^k*y i)≤Int.floor ((2 : ℝ)^k*x i)+2
  constructor
  · have hh : (Int.floor ((2 : ℝ)^k*x i) : ℝ)-2≤Int.floor ((2 : ℝ)^k*y i) := by linarith
    exact_mod_cast hh
  · have hh : (Int.floor ((2 : ℝ)^k*y i) : ℝ)≤Int.floor ((2 : ℝ)^k*x i)+2 := by linarith
    exact_mod_cast hh

 theorem closedBall_subset_dyadic_neighbour_union (d k : ℕ) (x : GridSpace d) (r : ℝ)
    (hmesh : (2 : ℝ)^k*r≤1) :
    Metric.closedBall x r⊆⋃ a : dyadicNeighbourLabels (dyadicIndex d k x),dyadicCube d k a.1 := by
  intro y hy
  exact Set.mem_iUnion.mpr ⟨⟨dyadicIndex d k y,dyadicIndex_mem_neighbourLabels d k hy hmesh⟩,rfl⟩

 theorem measure_closedBall_le_of_dyadic_bound (d k : ℕ) (ν : Measure (GridSpace d))
    (x : GridSpace d) (r : ℝ) (hmesh : (2 : ℝ)^k*r≤1) (A : ℝ≥0∞)
    (hA : ∀ a : Fin d → ℤ,ν (dyadicCube d k a)≤A) :
    ν (Metric.closedBall x r)≤(5 : ℝ≥0∞)^d*A := by
  let : Fintype (dyadicNeighbourLabels (dyadicIndex d k x)) :=
    (dyadicNeighbourLabels_finite (dyadicIndex d k x)).fintype
  have hcard : (Fintype.card (dyadicNeighbourLabels (dyadicIndex d k x)) : ℝ≥0∞)≤(5 : ℝ≥0∞)^d := by
    have hb := dyadicNeighbourLabels_card_le (dyadicIndex d k x)
    rw [Nat.card_eq_fintype_card] at hb
    exact_mod_cast hb
  calc
    _ ≤ ν (⋃ a : dyadicNeighbourLabels (dyadicIndex d k x),dyadicCube d k a.1) :=
      measure_mono (closedBall_subset_dyadic_neighbour_union d k x r hmesh)
    _ ≤ ∑' a : dyadicNeighbourLabels (dyadicIndex d k x),ν (dyadicCube d k a.1) := measure_iUnion_le _
    _ ≤ ∑' _ : dyadicNeighbourLabels (dyadicIndex d k x),A := ENNReal.tsum_le_tsum (fun a => hA a.1)
    _ = (Fintype.card (dyadicNeighbourLabels (dyadicIndex d k x)) : ℝ≥0∞)*A := by simp [tsum_fintype]
    _ ≤ _ := mul_le_mul' hcard le_rfl

end HarmonicMeasure.Approximation

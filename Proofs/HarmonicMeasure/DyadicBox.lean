module

public import HarmonicMeasure.DyadicCubes
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section


/-! A genuine finite set of labels for all level-j dyadic cubes meeting the
closed unit ball. The explicit O(2^(dj)) cardinal bound is proved from the
actual coordinate floors, rather than supplied as a counting premise. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal
namespace HarmonicMeasure.Approximation

def dyadicIndexBox (d j : ℕ) : Set (Fin d → ℤ) :=
  {a | ∀ i,-((2^j : ℕ) : ℤ)≤a i ∧ a i≤((2^j : ℕ) : ℤ)}

 theorem dyadicIndexBox_finite (d j : ℕ) : (dyadicIndexBox d j).Finite := by
  exact Set.Finite.pi' (fun _ : Fin d => Set.finite_Icc _ _)

 theorem dyadicIndexBox_card_le (d j : ℕ) : Nat.card (dyadicIndexBox d j)≤(3*2^j)^d := by
  have hpow : ((2^j : ℕ) : ℤ)=(2 : ℤ)^j := by norm_cast
  let width : ℕ := 2*2^j+1
  let f : dyadicIndexBox d j → (Fin d → Fin width) := fun a i =>
    ⟨(a.1 i+((2^j : ℕ) : ℤ)).toNat,by
      have hl := (a.2 i).1
      have hu := (a.2 i).2
      dsimp [width]
      omega⟩
  have hf : Injective f := by
    intro a b hab
    apply Subtype.ext
    funext i
    have hi := congrArg Fin.val (congrFun hab i)
    have ha := (a.2 i).1
    have hb := (b.2 i).1
    change (a.1 i+((2^j : ℕ) : ℤ)).toNat=(b.1 i+((2^j : ℕ) : ℤ)).toNat at hi
    omega
  calc
    Nat.card (dyadicIndexBox d j)≤Nat.card (Fin d → Fin width) := Nat.card_le_card_of_injective f hf
    _ = width^d := by simp [Nat.card_eq_fintype_card]
    _ ≤ (3*2^j)^d := by
      apply Nat.pow_le_pow_left
      dsimp [width]
      have hp : 0<(2 : ℕ)^j := by positivity
      omega

 theorem dyadicIndex_mem_box (d j : ℕ) {x : GridSpace d} (hx : ‖x‖≤1) :
    dyadicIndex d j x∈dyadicIndexBox d j := by
  intro i
  have hnorm : |x i|≤1 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x i).trans hx
  have hcoords := abs_le.mp hnorm
  have hp : (0 : ℝ)<2^j := by positivity
  have hpow : ((((2^j : ℕ) : ℤ)) : ℝ)=(2 : ℝ)^j := by norm_cast
  change -((2^j : ℕ) : ℤ)≤Int.floor ((2 : ℝ)^j*x i) ∧
    Int.floor ((2 : ℝ)^j*x i)≤((2^j : ℕ) : ℤ)
  constructor
  · apply Int.le_floor.mpr
    rw [Int.cast_neg,hpow]
    nlinarith [hcoords.1]
  · have hh : (2 : ℝ)^j*x i≤(2 : ℝ)^j := by nlinarith [hcoords.2]
    have hh' := Int.floor_mono hh
    rw [←hpow,Int.floor_intCast] at hh'
    simpa only [hpow] using hh'

end HarmonicMeasure.Approximation

module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic

@[expose] public section


/-! Compact Harnack propagation for an actual family of nonnegative functions.
Mathlib's preconnected-space induction (Johannes Hölzl, Mario Carneiro,
Yury Kudryashov, Apache-2.0) is reused to propagate genuine local two-sided
bounds; compact-set induction then makes the constant uniform. The theorem
has no global comparison premise and contains no harmonicity surrogate.
-/

noncomputable section
open Set Filter
open scoped Topology

namespace HarmonicMeasure.Potential

theorem uniform_comparison_of_local_comparison
    {X J : Type*} [TopologicalSpace X] (F : J → X → ℝ)
    (hF : ∀ i x, 0 ≤ F i x) (C : Set X) (hc : IsCompact C)
    (hconn : IsPreconnected C) (hne : C.Nonempty)
    (hlocal : ∀ x ∈ C, ∃ D : ℝ, 1 ≤ D ∧
      ∀ᶠ y in 𝓝[C] x, ∀ i, F i y ≤ D * F i x ∧ F i x ≤ D * F i y) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ i, F i x ≤ D * F i y := by
  let P : X → X → Prop := fun x y => ∃ D : ℝ, 1 ≤ D ∧
    ∀ i, F i x ≤ D * F i y ∧ F i y ≤ D * F i x
  have htrans (x y z : X) (hxy : P x y) (hyz : P y z) : P x z := by
    obtain ⟨A,hA,hAB⟩ := hxy
    obtain ⟨B,hB,hBC⟩ := hyz
    refine ⟨A*B, by nlinarith [mul_nonneg (by linarith : 0 ≤ A-1) (by linarith : 0 ≤ B-1)], ?_⟩
    intro i
    constructor
    · calc
        F i x ≤ A * F i y := (hAB i).1
        _ ≤ A * (B * F i z) := mul_le_mul_of_nonneg_left (hBC i).1 (by linarith)
        _ = (A*B)*F i z := by ring
    · calc
        F i z ≤ B * F i y := (hBC i).2
        _ ≤ B * (A * F i x) := mul_le_mul_of_nonneg_left (hAB i).2 (by linarith)
        _ = (A*B)*F i x := by ring
  have hpairs (x : X) (hx : x ∈ C) (y : X) (hy : y ∈ C) : P x y := by
    apply hconn.induction₂' P ?_ (fun _ _ _ _ _ _ h1 h2 => htrans _ _ _ h1 h2) hx hy
    intro z hz
    obtain ⟨D,hD,he⟩ := hlocal z hz
    filter_upwards [he] with t ht
    exact ⟨⟨D,hD,fun i => ⟨(ht i).2,(ht i).1⟩⟩,
      ⟨D,hD,fun i => ⟨(ht i).1,(ht i).2⟩⟩⟩
  obtain ⟨b,hb⟩ := hne
  let Q : Set X → Prop := fun S => ∃ D : ℝ, 1 ≤ D ∧
    ∀ x ∈ S, ∀ i, F i x ≤ D * F i b ∧ F i b ≤ D * F i x
  have hQC : Q C := by
    refine hc.induction_on (p := Q) ?_ ?_ ?_ ?_
    · exact ⟨1,le_rfl,fun _ hx => False.elim hx⟩
    · intro S T hST hT
      obtain ⟨D,hD,hDb⟩ := hT
      exact ⟨D,hD,fun x hx => hDb x (hST hx)⟩
    · intro S T hS hT
      obtain ⟨A,hA,hAb⟩ := hS
      obtain ⟨B,hB,hBb⟩ := hT
      refine ⟨max A B, le_trans hA (le_max_left _ _), ?_⟩
      intro x hx i
      obtain hx|hx := hx
      · exact ⟨(hAb x hx i).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hF i b)),
          (hAb x hx i).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hF i x))⟩
      · exact ⟨(hBb x hx i).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hF i b)),
          (hBb x hx i).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hF i x))⟩
    · intro x hx
      obtain ⟨A,hA,hAb⟩ := hpairs x hx b hb
      obtain ⟨B,hB,hBx⟩ := hlocal x hx
      let S : Set X := {y | ∀ i, F i y ≤ B*F i x ∧ F i x ≤ B*F i y}
      refine ⟨S,hBx, B*A, by nlinarith [mul_nonneg (by linarith : 0 ≤ A-1) (by linarith : 0 ≤ B-1)], ?_⟩
      intro y hy i
      constructor
      · calc
          F i y ≤ B*F i x := (hy i).1
          _ ≤ B*(A*F i b) := mul_le_mul_of_nonneg_left (hAb i).1 (by linarith)
          _ = (B*A)*F i b := by ring
      · calc
          F i b ≤ A*F i x := (hAb i).2
          _ ≤ A*(B*F i y) := mul_le_mul_of_nonneg_left (hy i).2 (by linarith)
          _ = (B*A)*F i y := by ring
  obtain ⟨D,hD,hDb⟩ := hQC
  refine ⟨D*D, by nlinarith, ?_⟩
  intro x hx y hy i
  calc
    F i x ≤ D*F i b := (hDb x hx i).1
    _ ≤ D*(D*F i y) := mul_le_mul_of_nonneg_left (hDb y hy i).2 (by linarith)
    _ = (D*D)*F i y := by ring

end HarmonicMeasure.Potential

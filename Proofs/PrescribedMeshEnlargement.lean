module

public import HarmonicMeasure.FiniteMeshEnergy
public import MeshExpandedBallGeometry

@[expose] public section


/-! A genuine cofinal subsequence meets every prescribed enlargement scale.
The literal affine closed-ball images remain pairwise disjoint and lie in the
same open unit parent ball. Existing actual mesh geometry is reused. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Metric Filter
open scoped NNReal ENNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 600000

theorem exists_strictMono_mesh_enlargement_subsequence
    (L : ℕ → NNReal) (hL : Tendsto (fun n => (L n : ℝ)) atTop atTop)
    (A : ℕ → ℝ) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto r atTop atTop ∧
      ∀ j, 2 * A j ≤ (L (r j) : ℝ) := by
  have hEvent (j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, 2 * A j ≤ (L n : ℝ) :=
    eventually_atTop.mp (hL.eventually (eventually_ge_atTop (2 * A j)))
  choose N hN using hEvent
  let r : ℕ → ℕ := fun n => Nat.rec (N 0)
    (fun j previous => max (previous + 1) (N (j+1))) n
  have hSucc (j : ℕ) : r (j+1) = max (r j + 1) (N (j+1)) := rfl
  have hNle (j : ℕ) : N j ≤ r j := by
    cases j with
    | zero => exact le_rfl
    | succ j => rw [hSucc]; exact le_max_right _ _
  have hStep (j : ℕ) : r j < r (j+1) := by
    rw [hSucc]
    exact (Nat.lt_succ_self (r j)).trans_le (le_max_left _ _)
  have hMono : StrictMono r := strictMono_nat_of_lt_succ hStep
  exact ⟨r,hMono,hMono.tendsto_atTop,fun j => hN j (r j) (hNle j)⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [Nontrivial X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

theorem FiniteMeshAssignment.system_expanded_balls
    {E D : Set X} {k : NNReal} (Q : FiniteMeshAssignment E D k)
    (hk : k ≤ 1) (hz : ∀ x∈E, ‖x‖ ≤ (1/4 : ℝ))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (A : ℝ) (hA : 0 ≤ A) (hScale : 2*A ≤ (L : ℝ)) :
    Pairwise (fun i j => Disjoint
      ((Q.system hk hz L hL).maps i '' closedBall (0 : X) A)
      ((Q.system hk hz L hL).maps j '' closedBall (0 : X) A)) ∧
    ∀ i, (Q.system hk hz L hL).maps i '' closedBall (0 : X) A ⊆ ball (0 : X) 1 :=
  meshAffineSystem_expanded_balls Q.centre Q.mesh Q.mesh_ne_zero
    (fun i => (Q.mesh_le i).trans hk) (fun i => hz _ (Q.centre_mem i)) Q.separated L hL A hA hScale

end HarmonicMeasure.Approximation

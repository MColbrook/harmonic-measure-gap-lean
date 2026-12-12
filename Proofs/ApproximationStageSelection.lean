module

public import Mathlib.Tactic

@[expose] public section


/-! Deterministic final choices in Section7. The bandwidth is chosen after
s, positive source mass M0 and the desired error, before any approximation
family. A later stage can satisfy all explicit eventual constraints.
The diagonal theorem records energy and proximity bounds only; it does not
assert capacity convergence or infer convergence from weak convergence. -/
noncomputable section
open Filter
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

theorem exists_positive_bandwidth_with_dimension_error
    (s M0 ε ηmax : ℝ) (hs : 0 ≤ s) (hM0 : 0 < M0) (hε : 0 < ε) (hMax : 0 < ηmax) :
    ∃ η : ℝ, 0 < η ∧ η < ηmax ∧ η < 1 ∧ 4*s*η/M0 ≤ ε/2 := by
  let η : ℝ := min (ηmax/2) (min (1/2) (ε*M0/(8*(s+1))))
  have hs1 : 0 < s+1 := by linarith
  have hη : 0 < η := by
    dsimp only [η]
    exact lt_min (half_pos hMax) (lt_min (by norm_num) (by positivity))
  have hηmax : η < ηmax :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hMax)
  have hη1 : η < 1 := by
    have h : η ≤ (1 : ℝ)/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hCandidate : η ≤ ε*M0/(8*(s+1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hMul : η*(8*(s+1)) ≤ ε*M0 :=
    (le_div_iff₀ (by positivity : 0 < (8 : ℝ)*(s+1))).mp hCandidate
  refine ⟨η, hη, hηmax, hη1, ?_⟩
  apply (div_le_iff₀ hM0).2
  nlinarith only [hMul, hη.le]

theorem exists_bandwidth_for_eventual_stage_selection
    (s M0 ε ηmax : ℝ) (hs : 0 ≤ s) (hM0 : 0 < M0) (hε : 0 < ε) (hMax : 0 < ηmax) :
    ∃ η : ℝ, 0 < η ∧ η < ηmax ∧ η < 1 ∧
      ∀ (dimension : ℕ → ℝ) (C : ℕ → Prop),
        (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, s-4*s*η/M0-δ ≤ dimension n) →
        (∀ᶠ n in atTop, C n) →
        ∀ j : ℕ, ∃ n : ℕ, j ≤ n ∧ C n ∧ s-ε ≤ dimension n := by
  obtain ⟨η, hη, hηmax, hη1, hLoss⟩ :=
    exists_positive_bandwidth_with_dimension_error s M0 ε ηmax hs hM0 hε hMax
  refine ⟨η, hη, hηmax, hη1, ?_⟩
  intro dimension C hLower hC j
  have hAll : ∀ᶠ n in atTop, j ≤ n ∧ C n ∧ s-ε ≤ dimension n := by
    filter_upwards [eventually_ge_atTop j, hC, hLower (ε/2) (half_pos hε)]
      with n hIndex hCn hDim
    exact ⟨hIndex, hCn, by linarith only [hDim, hLoss]⟩
  exact hAll.exists

theorem exists_diagonal_dimension_energy_mesh_selection
    (s M0 ε ηmax A : ℕ → ℝ) (T : ℝ) (E0 : ℝ≥0∞)
    (dimension : ℕ → ℝ → ℕ → ℝ≥0)
    (L coarseMesh : ℕ → ℝ → ℕ → ℝ) (energy : ℕ → ℝ → ℕ → ℝ≥0∞)
    (hs : ∀ j, 0 ≤ s j) (hM0 : ∀ j, 0 < M0 j)
    (hε : ∀ j, 0 < ε j) (hMax : ∀ j, 0 < ηmax j)
    (hLower : ∀ j η, 0 < η → η < ηmax j → η < 1 →
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, s j-4*s j*η/M0 j-δ ≤ (dimension j η n : ℝ))
    (hL : ∀ j η, 0 < η → η < ηmax j → η < 1 →
      ∀ᶠ n in atTop, max T (2*A j) ≤ L j η n)
    (hEnergy : ∀ j η, 0 < η → η < ηmax j → η < 1 →
      ∀ᶠ n in atTop, energy j η n ≤ E0+ENNReal.ofReal (ε j))
    (hMesh : ∀ j η, 0 < η → η < ηmax j → η < 1 →
      ∀ᶠ n in atTop, coarseMesh j η n ≤ ε j) :
    ∃ (η : ℕ → ℝ) (index : ℕ → ℕ), Tendsto index atTop atTop ∧
      ∀ j, 0 < η j ∧ η j < ηmax j ∧ η j < 1 ∧ j ≤ index j ∧
        max T (2*A j) ≤ L j (η j) (index j) ∧
        energy j (η j) (index j) ≤ E0+ENNReal.ofReal (ε j) ∧
        coarseMesh j (η j) (index j) ≤ ε j ∧
        s j-ε j ≤ (dimension j (η j) (index j) : ℝ) := by
  have hExist (j : ℕ) : ∃ η : ℝ, 0 < η ∧ η < ηmax j ∧ η < 1 ∧
      ∃ n : ℕ, j ≤ n ∧
        (max T (2*A j) ≤ L j η n ∧ energy j η n ≤ E0+ENNReal.ofReal (ε j) ∧
          coarseMesh j η n ≤ ε j) ∧ s j-ε j ≤ (dimension j η n : ℝ) := by
    obtain ⟨η, hη, hηmax, hη1, hSelect⟩ := exists_bandwidth_for_eventual_stage_selection
      (s j) (M0 j) (ε j) (ηmax j) (hs j) (hM0 j) (hε j) (hMax j)
    have hC := (hL j η hη hηmax hη1).and
      ((hEnergy j η hη hηmax hη1).and (hMesh j η hη hηmax hη1))
    obtain ⟨n, hn, hCn, hDn⟩ := hSelect (fun n => (dimension j η n : ℝ))
      (fun n => max T (2*A j) ≤ L j η n ∧ energy j η n ≤ E0+ENNReal.ofReal (ε j) ∧
        coarseMesh j η n ≤ ε j) (hLower j η hη hηmax hη1) hC j
    exact ⟨η, hη, hηmax, hη1, n, hn, hCn, hDn⟩
  choose η hη hηmax hη1 index hIndex hC hDim using hExist
  refine ⟨η, index, tendsto_atTop_mono hIndex tendsto_id, ?_⟩
  intro j
  exact ⟨hη j, hηmax j, hη1 j, hIndex j, (hC j).1, (hC j).2.1, (hC j).2.2, hDim j⟩

end HarmonicMeasure.WitnessEntropy

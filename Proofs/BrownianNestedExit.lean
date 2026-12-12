module

public import BrownianRestartEvent

@[expose] public section


/-! Literal bounded-domain stopping and immediate exits. These identify
actual Brownian exit-law integrals, including Borel landing sets, and supply
the geometric frontier split for a killed surrounding ball. No desired
cylinder comparison or nonzero hitting probability is an assumption.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal
open scoped Classical

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem brownianExitLaw_apply_of_not_mem (d : ℕ)
    (U : Set (Ambient d)) (hU : IsOpen U) (x : Ambient d) (hx : x∉U)
    (A : Set (Ambient d)) (hA : MeasurableSet A) :
    brownianExitLaw d U hU x A = if x∈A then 1 else 0 := by
  rw [brownianExitLaw_apply_hitEvent d U hU x A hA]
  have hzero : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x, omega 0=x :=
    MarkovProcess.SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
      MarkovProcess.isConservative_heatSemigroupE MarkovProcess.kolmogorovRegular_heatSemigroupE x
  have he : brownianHitEvent d U A =ᵐ[MarkovProcess.brownianMotionE x]
      (if x∈A then univ else ∅) := by
    filter_upwards [hzero] with omega h0
    have ht : exitTime U omega=0 := by
      apply le_antisymm ?_ bot_le
      exact exitTime_le_of_notMem U omega 0 (by simpa only [h0] using hx)
    have hh : omega∈brownianHitEvent d U A ↔ x∈A := by
      simp [brownianHitEvent,exitTimeTop_apply,untopD_exitTime,ht,h0]
    by_cases hxa : x∈A <;> simp only [hxa,ite_true,ite_false,mem_univ,mem_empty_iff_false]
    · exact propext (hh.trans (iff_true_intro hxa))
    · exact propext (hh.trans (iff_false_intro hxa))
  rw [measure_congr he]
  split_ifs <;> simp

theorem brownian_exit_ae_finite_of_subset_ball (d : ℕ) (hd : 1≤d)
    (V : Set (Ambient d)) (c : Ambient d) {R : ℝ} (hR : 0<R)
    (hsub : V⊆ball c R) (x : Ambient d) :
    ∀ᵐ omega ∂MarkovProcess.brownianMotionE x, exitTime V omega<⊤ := by
  have hf := brownian_ball_center_exit_ae_finite d hd c hR x
  filter_upwards [hf] with omega hfin
  exact (exitTime_mono_set d hsub omega).trans_lt hfin

theorem brownianExitLaw_eq_restart_of_ae_finite (d : ℕ)
    (U V : Set (Ambient d)) (hU : IsOpen U) (hV : IsOpen V) (hsub : V⊆U)
    (x : Ambient d)
    (hfin : ∀ᵐ omega ∂MarkovProcess.brownianMotionE x,exitTime V omega<⊤)
    (A : Set (Ambient d)) (hA : MeasurableSet A) :
    brownianExitLaw d U hU x A =
      ∫⁻ y,brownianExitLaw d U hU y A ∂brownianExitLaw d V hV x := by
  rw [brownianExitLaw_apply_hitEvent d U hU x A hA]
  have hM := measurableSet_brownianHitEvent d U hU A hA
  have he : brownianHitEvent d U A =ᵐ[MarkovProcess.brownianMotionE x]
      {omega | exitTime V omega<⊤ ∧
        shift ((exitTime V omega).toNNReal) omega∈brownianHitEvent d U A} := by
    filter_upwards [hfin] with omega hf
    have hle : (((exitTime V omega).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ exitTime U omega := by
      rw [ENNReal.coe_toNNReal hf.ne]
      exact exitTime_mono_set d hsub omega
    have hh := brownianHitEvent_shift_iff_of_le d U A omega _ hle
    exact propext ⟨fun h => ⟨hf,hh.mpr h⟩,fun h => hh.mp h.2⟩
  rw [measure_congr he,brownian_restarted_path_event_eq d V hV x _ hM]
  apply lintegral_congr
  intro y
  exact (brownianExitLaw_apply_hitEvent d U hU y A hA).symm

theorem frontier_inter_compl_closed_subset (d : ℕ)
    (V K : Set (Ambient d)) (hV : IsOpen V) (hK : IsClosed K) :
    frontier (V∩Kᶜ)⊆K∪frontier V := by
  intro x hx
  by_cases hxK : x∈K
  · exact Or.inl hxK
  · right
    have hD : IsOpen (V∩Kᶜ) := hV.inter hK.isOpen_compl
    rw [frontier,hD.interior_eq] at hx
    have hclos : x∈closure V := closure_mono inter_subset_left hx.1
    have hnot : x∉V := fun hxV => hx.2 ⟨hxV,hxK⟩
    rw [frontier,hV.interior_eq]
    exact ⟨hclos,hnot⟩

end HarmonicMeasure.Heat

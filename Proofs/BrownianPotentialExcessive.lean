module

public import BrownianHeatKernel
public import HeatTailC0
public import NewtonianMixedEnergy
public import MarkovProcess.Trajectory.ExcessiveStopping
public import MarkovProcess.Trajectory.ExitLaw

@[expose] public section


/-! Actual Brownian exit-law domination by the normalized Newtonian kernel.
Scott Armstrong's pinned Apache-2.0 excessive-function optional-stopping and
Fatou proof is reused. Its semigroup premise is discharged by the literal
atomic-safe heat-tail identity. The singular diagonal is retained through
monotone convergence in ENNReal. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal ZeroAtInfty NNReal

namespace HarmonicMeasure.Heat

theorem regularizedPotentialC0_isZeroExcessive (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    MarkovProcess.heatSemigroupE.IsLambdaExcessive 0
      (regularizedPotentialC0 d hd μ K hK hμ τ hτ) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  intro t x
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  change brownianC0Semigroup d t (regularizedPotentialC0 d hd μ K hK hμ τ hτ) x ≤
    (regularizedPotential d μ τ x).toReal
  by_cases ht : t = 0
  · subst t
    rw [MarkovProcess.Semigroup.StronglyContinuousContractionSemigroup.zero_apply]
    exact le_rfl
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    rw [brownianC0Semigroup_apply_pos d htpos]
    change realHeat d ((t : ℝ) / 2) (fun y => (regularizedPotential d μ τ y).toReal) x ≤ _
    rw [(realHeat_regularizedPotential d hd μ K hK hμ
      (div_pos (NNReal.coe_pos.mpr htpos) (by norm_num)) hτ x).2]
    exact ENNReal.toReal_mono
      (regularizedPotential_ne_top_of_compact_source d hd μ hτ K hK hμ x)
      ((regularizedPotential_antitone d μ x) (le_add_of_nonneg_right (by positivity)))

def brownianExitLaw (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U) (x : Ambient d) :
    Measure (Ambient d) :=
  MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU x

theorem brownianExitLaw_mass_le_one (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (x : Ambient d) : brownianExitLaw d U hU x univ ≤ 1 := by
  rw [brownianExitLaw,
    MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
  exact prob_le_one

instance isFiniteMeasure_brownianExitLaw (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (x : Ambient d) : IsFiniteMeasure (brownianExitLaw d U hU x) :=
  ⟨(brownianExitLaw_mass_le_one d U hU x).trans_lt (by simp)⟩

theorem lintegral_brownianExitLaw (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    (x : Ambient d) {F : Ambient d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂brownianExitLaw d U hU x) =
      ∫⁻ omega in {omega | MarkovProcess.ContinuousPath.exitTime U omega < ⊤},
        F (omega ((MarkovProcess.ContinuousPath.exitTimeTop U omega).untopD 0))
        ∂MarkovProcess.brownianMotionE x := by
  unfold brownianExitLaw MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
  rw [Kernel.lintegral_map _
      (MarkovProcess.ContinuousPath.measurable_eval_untopD_exitTimeTop U hU) _ hF,
    Kernel.lintegral_restrict]
  rfl

theorem brownianExitLaw_compl_frontier (d : ℕ) (U : Set (Ambient d)) (hU : IsOpen U)
    {x : Ambient d} (hx : x ∈ U) : brownianExitLaw d U hU x (frontier U)ᶜ = 0 :=
  MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_compl_frontier
    MarkovProcess.isConservative_heatSemigroupE U hU
    MarkovProcess.kolmogorovRegular_heatSemigroupE hx

theorem lintegral_regularizedPotential_brownianExitLaw_le (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (x y : Ambient d)
    {τ : ℝ} (hτ : 0 < τ) :
    (∫⁻ z, regularizedPotential d (Measure.dirac y) τ z ∂brownianExitLaw d U hU x) ≤
      regularizedPotential d (Measure.dirac y) τ x := by
  let v := regularizedPotentialC0 d hd (Measure.dirac y) {y} isCompact_singleton
    (by simp) τ hτ
  have hv := regularizedPotentialC0_isZeroExcessive d hd (Measure.dirac y)
    {y} isCompact_singleton (by simp) hτ
  have hstop := hv.lintegral_discountedValue_exitTime_le
    MarkovProcess.isConservative_heatSemigroupE
    (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d))
    MarkovProcess.kolmogorovRegular_heatSemigroupE U hU x
  have hfin (z : Ambient d) : regularizedPotential d (Measure.dirac y) τ z ≠ ⊤ :=
    regularizedPotential_ne_top_of_compact_source d hd (Measure.dirac y) hτ {y}
      isCompact_singleton (by simp) z
  have hvval (z : Ambient d) : ENNReal.ofReal (v z) =
      regularizedPotential d (Measure.dirac y) τ z := ENNReal.ofReal_toReal (hfin z)
  change (∫⁻ omega,
    ({omega | MarkovProcess.ContinuousPath.exitTime U omega < ⊤} : Set _).indicator
      (fun omega => ENNReal.ofReal (Real.exp (-0 *
        (MarkovProcess.ContinuousPath.exitTime U omega).toReal)) *
        ENNReal.ofReal (v (omega ((MarkovProcess.ContinuousPath.exitTime U omega).untopD 0)))) omega
      ∂MarkovProcess.brownianMotionE x) ≤ ENNReal.ofReal (v x) at hstop
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, hvval] at hstop
  rw [lintegral_brownianExitLaw d U hU x (regularizedPotential_measurable d (Measure.dirac y) τ),
    ←lintegral_indicator (MarkovProcess.ContinuousPath.measurableSet_exitTime_lt_top U hU)]
  exact hstop

theorem newtonianPotential_brownianExitLaw_le_kernel (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (x y : Ambient d) :
    newtonianPotential d (brownianExitLaw d U hU x) y ≤ newtonianKernel d y x := by
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hτpos (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hτanti : Antitone τ := by
    intro n m hnm
    apply one_div_le_one_div_of_le (by positivity : 0 < (n : ℝ) + 1)
    exact_mod_cast Nat.add_le_add_right hnm 1
  have hmono (z : Ambient d) : Monotone (fun n => regularizedPotential d (Measure.dirac y) (τ n) z) :=
    fun _ _ hnm => (regularizedPotential_antitone d (Measure.dirac y) z) (hτanti hnm)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone
    (μ := brownianExitLaw d U hU x)
    (fun n => (regularizedPotential_measurable d (Measure.dirac y) (τ n)).aemeasurable)
    (ae_of_all _ hmono)
    (ae_of_all _ fun z => regularizedPotential_tendsto d hd (Measure.dirac y) z)
  have htotal : (∫⁻ z, newtonianPotential d (Measure.dirac y) z
      ∂brownianExitLaw d U hU x) = newtonianPotential d (brownianExitLaw d U hU x) y := by
    unfold newtonianPotential
    simp only [lintegral_dirac]
    exact lintegral_congr (fun z => newtonianKernel_symm d z y)
  rw [htotal] at hlim
  have hright := regularizedPotential_tendsto d hd (Measure.dirac y) x
  have hrightval : newtonianPotential d (Measure.dirac y) x = newtonianKernel d y x := by
    simp only [newtonianPotential, lintegral_dirac]
    exact newtonianKernel_symm d x y
  rw [hrightval] at hright
  exact le_of_tendsto_of_tendsto hlim hright (Eventually.of_forall fun n =>
    lintegral_regularizedPotential_brownianExitLaw_le d hd U hU x y (hτpos n))


end HarmonicMeasure.Heat

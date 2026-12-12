module

public import BrownianBallUniform

@[expose] public section


/-! Actual spherical mean values for Borel Brownian hitting probabilities.
The genuine stopped Markov theorem is applied to the literal finite-hit
event. Its stopping law is identified with ordinary surface measure by the
proved ball-centre exit theorem, rather than supplied as a harmonicity axiom.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction
open scoped Topology ENNReal NNReal

namespace HarmonicMeasure.Heat
open MarkovProcess.ContinuousPath

theorem exitTime_lt_of_closure_subset_open (d : ℕ) (U V : Set (Ambient d))
    (hU : IsOpen U) (hV : IsOpen V) (hsub : closure V ⊆ U)
    (omega : MarkovProcess.ContinuousPath (Ambient d)) (h0 : omega 0 ∈ V)
    (hfin : exitTime V omega ≠ ⊤) : exitTime V omega < exitTime U omega := by
  have hle := exitTime_mono_set d (fun y hy => hsub (subset_closure hy)) omega
  apply lt_of_le_of_ne hle
  intro he
  have hfrontV := coordinate_exitTime_mem_frontier V hV omega h0 hfin
  have hfrontU := coordinate_exitTime_mem_frontier U hU omega (hsub (subset_closure h0))
    (by rw [←he]; exact hfin)
  rw [←he] at hfrontU
  have hinside : omega (exitTime V omega).toNNReal ∈ interior U := by
    rw [hU.interior_eq]
    exact hsub (frontier_subset_closure hfrontV)
  exact Set.disjoint_left.mp disjoint_interior_frontier hinside hfrontU

theorem brownianExitLaw_spherical_mean (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (c : Ambient d) {R : ℝ} (hR : 0 < R) (hclosed : closedBall c R ⊆ U) :
    brownianExitLaw d U hU c A =
      ∫⁻ y, brownianExitLaw d U hU y A
        ∂HarmonicMeasure.Potential.translatedUniformSphereMeasure d (by omega) c R := by
  let V := ball c R
  have hV : IsOpen V := isOpen_ball
  let Q : Kernel (Ambient d) (MarkovProcess.ContinuousPath (Ambient d)) :=
    MarkovProcess.SubMarkovKernelSemigroup.IsConservative.continuousProcess
      MarkovProcess.heatSemigroupE MarkovProcess.isConservative_heatSemigroupE
  let τ := exitTimeTop V
  have hτ : IsStoppingTime (canonicalFiltration (alpha := Ambient d)) τ := isStoppingTime_exitTime V hV
  let H := brownianHitEvent d U A
  have hH : MeasurableSet H := measurableSet_brownianHitEvent d U hU A hA
  have hfin : ∀ᵐ omega ∂Q c, τ omega < ⊤ :=
    brownian_ball_center_exit_ae_finite d (by omega) c hR c
  have hrestrict : (Q c).restrict {omega | τ omega < ⊤} = Q c :=
    Measure.restrict_eq_self_of_ae_mem hfin
  have hshiftmeas := measurable_shift_untopD_stoppingTime τ hτ
  have hstop := (MarkovProcess.isFellerKernelSemigroupE (E := Ambient d)).continuousProcess_restrict_map_shift_stoppingTime_lt_top
    MarkovProcess.heatSemigroupE MarkovProcess.isConservative_heatSemigroupE
    MarkovProcess.kolmogorovRegular_heatSemigroupE c τ hτ univ MeasurableSet.univ
  simp only [univ_inter] at hstop
  rw [hrestrict] at hstop
  have hstopA := congrArg (fun μ : Measure (MarkovProcess.ContinuousPath (Ambient d)) => μ H) hstop
  rw [Measure.map_apply hshiftmeas hH, Measure.bind_apply hH (Kernel.aemeasurable _)] at hstopA
  change Q c ((fun omega => shift ((τ omega).untopD 0) omega) ⁻¹' H) =
    ∫⁻ omega, Q (omega ((τ omega).untopD 0)) H ∂Q c at hstopA
  have hzero := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.ae_eval_zero_eq
    MarkovProcess.isConservative_heatSemigroupE MarkovProcess.kolmogorovRegular_heatSemigroupE c
  have hbefore : ∀ᵐ omega ∂Q c,
      (((τ omega).untopD 0 : ℝ≥0) : ℝ≥0∞) < exitTime U omega := by
    filter_upwards [hfin, hzero] with omega hf h0
    have hclos : closure V ⊆ U :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hclosed
    have ht := exitTime_lt_of_closure_subset_open d U V hU hV hclos omega
      (h0 ▸ mem_ball_self hR) hf.ne
    have hcoe : (((τ omega).untopD 0 : ℝ≥0) : ℝ≥0∞) = exitTime V omega := by
      rw [untopD_exitTimeTop_eq_toNNReal V omega hf.ne]
      exact ENNReal.coe_toNNReal (show exitTime V omega ≠ ⊤ from hf.ne)
    rwa [hcoe]
  have hevents : Q c H = Q c ((fun omega => shift ((τ omega).untopD 0) omega) ⁻¹' H) := by
    apply measure_congr
    filter_upwards [hbefore] with omega ht
    exact propext (brownianHitEvent_shift_iff d U A omega ((τ omega).untopD 0) ht).symm
  let κ := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU
  have hm : Measurable (fun y => brownianExitLaw d U hU y A) := κ.measurable_coe hA
  have heq : brownianExitLaw d (ball c R) isOpen_ball c =
      HarmonicMeasure.Potential.translatedUniformSphereMeasure d (by omega) c R :=
    congrArg (fun π : ProbabilityMeasure (Ambient d) => (π : Measure (Ambient d)))
      (ballCenterExitProbability_eq_uniform d hd c hR)
  calc
    _ = Q c H := brownianExitLaw_apply_hitEvent d U hU c A hA
    _ = Q c ((fun omega => shift ((τ omega).untopD 0) omega) ⁻¹' H) := hevents
    _ = ∫⁻ omega, Q (omega ((τ omega).untopD 0)) H ∂Q c := hstopA
    _ = ∫⁻ y, brownianExitLaw d U hU y A ∂brownianExitLaw d V hV c := by
      rw [lintegral_brownianExitLaw d V hV c hm]
      change (∫⁻ omega, Q (omega ((τ omega).untopD 0)) H ∂Q c) =
        ∫⁻ omega, brownianExitLaw d U hU (omega ((τ omega).untopD 0)) A
          ∂(Q c).restrict {omega | τ omega < ⊤}
      rw [hrestrict]
      apply lintegral_congr
      intro omega
      exact (brownianExitLaw_apply_hitEvent d U hU (omega ((τ omega).untopD 0)) A hA).symm
    _ = _ := by rw [heq]

theorem brownianExitLaw_spherical_mean_toReal (d : ℕ) (hd : 3 ≤ d)
    (U : Set (Ambient d)) (hU : IsOpen U) (A : Set (Ambient d)) (hA : MeasurableSet A)
    (c : Ambient d) {R : ℝ} (hR : 0 < R) (hclosed : closedBall c R ⊆ U) :
    (brownianExitLaw d U hU c A).toReal =
      ∫ y, (brownianExitLaw d U hU y A).toReal
        ∂HarmonicMeasure.Potential.translatedUniformSphereMeasure d (by omega) c R := by
  let κ := MarkovProcess.SubMarkovKernelSemigroup.IsConservative.exitLaw
    MarkovProcess.isConservative_heatSemigroupE U hU
  have hm : Measurable (fun y => brownianExitLaw d U hU y A) := κ.measurable_coe hA
  rw [integral_toReal hm.aemeasurable (ae_of_all _ fun y => measure_lt_top (brownianExitLaw d U hU y) A)]
  exact congrArg ENNReal.toReal (brownianExitLaw_spherical_mean d hd U hU A hA c hR hclosed)


end HarmonicMeasure.Heat

module

public import HarmonicMeasure.PathHittingAfterExit
public import BrownianHittingProbability
public import MarkovProcess.Trajectory.StoppingLtTop

@[expose] public section


/-! Actual Brownian hitting after an exit, by the pinned strong Markov
restart identity, and the resulting lower bound for hitting before exit.
Scott Armstrong's MarkovProcess restart theorem is reused with attribution;
no stochastic independence, restart law or killed-hit estimate is assumed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Heat
open MarkovProcess

set_option backward.isDefEq.respectTransparency false in
theorem brownian_after_exit_hit_mass_eq (d : ℕ)
    (A V : Set (Ambient d)) (hA : IsClosed A) (hV : IsOpen V) (x : Ambient d) :
    brownianMotionE x {ω | ContinuousPath.exitTime V ω < ⊤ ∧
      ContinuousPath.exitTime Aᶜ
        (ContinuousPath.shift ((ContinuousPath.exitTime V ω).toNNReal) ω) < ⊤}=
    ∫⁻ y,brownianExitLaw d Aᶜ hA.isOpen_compl y univ ∂brownianExitLaw d V hV x := by
  let τ := ContinuousPath.exitTimeTop V
  let H : Set (ContinuousPath (Ambient d)) := {ω | ContinuousPath.exitTime Aᶜ ω < ⊤}
  let F : Set (ContinuousPath (Ambient d)) := {ω | ContinuousPath.exitTime V ω < ⊤}
  have hτ := ContinuousPath.isStoppingTime_exitTime V hV
  have hs := ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have heval := ContinuousPath.measurable_eval_untopD_exitTimeTop V hV
  have hH : MeasurableSet H := ContinuousPath.measurableSet_exitTime_lt_top Aᶜ hA.isOpen_compl
  have hRestart := (isFellerKernelSemigroupE (E := Ambient d)).continuousProcess_restrict_map_shift_stoppingTime_lt_top
    heatSemigroupE isConservative_heatSemigroupE kolmogorovRegular_heatSemigroupE x τ hτ univ MeasurableSet.univ
  have hRestart' : ((brownianMotionE x).restrict F).map
      (fun ω => ContinuousPath.shift ((τ ω).untopD 0) ω)=
      ((brownianMotionE x).restrict F).bind (fun ω => brownianMotionE (ω ((τ ω).untopD 0))) := by
    simpa only [Set.univ_inter,F,τ,brownianMotionE,Kernel.comap,Kernel.coe_mk,
      Function.comp_def,ContinuousPath.exitTimeTop_apply] using hRestart
  have heq := congrArg (fun ν : Measure (ContinuousPath (Ambient d)) => ν H) hRestart'
  have hbind : Measurable (fun ω : ContinuousPath (Ambient d) =>
      brownianMotionE (ω ((τ ω).untopD 0))) := by
    simpa only [Function.comp_def,τ] using brownianMotionE.measurable.comp heval
  rw [Measure.map_apply hs hH,Measure.restrict_apply (hH.preimage hs),
    Measure.bind_apply hH hbind.aemeasurable] at heq
  have hMass (y : Ambient d) : brownianExitLaw d Aᶜ hA.isOpen_compl y univ=brownianMotionE y H := by
    rw [brownianExitLaw,SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
    rfl
  have hMassMeas : Measurable (fun y => brownianExitLaw d Aᶜ hA.isOpen_compl y univ) :=
    (SubMarkovKernelSemigroup.IsConservative.exitLaw isConservative_heatSemigroupE Aᶜ hA.isOpen_compl).measurable_coe MeasurableSet.univ
  rw [lintegral_brownianExitLaw d V hV x hMassMeas]
  simp_rw [hMass]
  convert heq using 1
  · congr 1
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,H,F,τ,
      ContinuousPath.exitTimeTop_apply,ContinuousPath.untopD_exitTime]
    exact and_comm

theorem brownian_after_exit_hit_mass_le (d : ℕ)
    (A V : Set (Ambient d)) (hA : IsClosed A) (hV : IsOpen V)
    (x : Ambient d) (hx : x∈V) (u : ℝ≥0∞)
    (hUpper : ∀ y∈frontier V,brownianExitLaw d Aᶜ hA.isOpen_compl y univ ≤ u) :
    brownianMotionE x {ω | ContinuousPath.exitTime V ω < ⊤ ∧
      ContinuousPath.exitTime Aᶜ
        (ContinuousPath.shift ((ContinuousPath.exitTime V ω).toNNReal) ω) < ⊤} ≤ u := by
  rw [brownian_after_exit_hit_mass_eq d A V hA hV x]
  calc
    _ ≤ ∫⁻ _y,u ∂brownianExitLaw d V hV x := by
      apply lintegral_mono_ae
      filter_upwards [show ∀ᵐ y ∂brownianExitLaw d V hV x,y∈frontier V from
        ae_iff.mpr (brownianExitLaw_compl_frontier d V hV hx)] with y hy
      exact hUpper y hy
    _ = u*brownianExitLaw d V hV x univ := lintegral_const _
    _ ≤ u*1 := mul_le_mul' le_rfl (brownianExitLaw_mass_le_one d V hV x)
    _ = u := mul_one _

theorem brownian_hit_mass_le_before_exit_add_outer_bound (d : ℕ)
    (A V : Set (Ambient d)) (hA : IsClosed A) (hV : IsOpen V)
    (x : Ambient d) (hx : x∈V) (u : ℝ≥0∞)
    (hUpper : ∀ y∈frontier V,brownianExitLaw d Aᶜ hA.isOpen_compl y univ ≤ u) :
    brownianExitLaw d Aᶜ hA.isOpen_compl x univ ≤
      brownianMotionE x {ω | ContinuousPath.exitTime Aᶜ ω < ContinuousPath.exitTime V ω}+u := by
  rw [brownianExitLaw,SubMarkovKernelSemigroup.IsConservative.exitLaw_apply_univ]
  have hSub : {ω : ContinuousPath (Ambient d) | ContinuousPath.exitTime Aᶜ ω < ⊤}⊆
      {ω | ContinuousPath.exitTime Aᶜ ω < ContinuousPath.exitTime V ω}∪
      {ω | ContinuousPath.exitTime V ω < ⊤ ∧ ContinuousPath.exitTime Aᶜ
        (ContinuousPath.shift ((ContinuousPath.exitTime V ω).toNNReal) ω) < ⊤} := by
    intro ω hω
    exact first_hit_before_exit_or_after_exit A V ω hω
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (brownian_after_exit_hit_mass_le d A V hA hV x hx u hUpper)))

end HarmonicMeasure.Heat

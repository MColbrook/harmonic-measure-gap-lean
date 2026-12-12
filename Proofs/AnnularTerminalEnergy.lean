module

public import PositiveEnergyInterpolation
public import AnnularTerminalLoss

@[expose] public section


/-! True full W+H energy on terminal reference balls, with one constant
before every word/time. Positive-time C3 bounds and the checked C2
nonnegative-function Taylor estimate control W without an assumed floor. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Contact HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [Nonempty I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_terminal_word_full_energy (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) (T : ℝ) (hT : 1≤T) :
    ∃ M : ℝ,0≤M ∧ ∀ w : List I,∀ η∈Icc (1 : ℝ) T,
      let v := normalizedHeatVacancy d S ν w η
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) (closedBall (0 : Euclidean d) 1) ∧
      (∫ x in closedBall (0 : Euclidean d) 1,energyWeight v x+‖rawHessian v x‖)≤M := by
  obtain ⟨B,hBpos,hAll⟩ := actual_normalized_heat_uniform_C3_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower 1 T 2 (by norm_num) hT (by norm_num)
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  let K : Set (Euclidean d) := closedBall 0 1
  letI : IsFiniteMeasure (volume.restrict K : Measure (Euclidean d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (isCompact_closedBall (0 : Euclidean d) 1).measure_lt_top⟩
  refine ⟨(9*B+4)*volume.real K,by positivity,?_⟩
  intro w η hη
  dsimp only
  let v : Euclidean d → ℝ := normalizedHeatVacancy d S ν w η
  have ht : 0<η := lt_of_lt_of_le zero_lt_one hη.1
  have hv : ContDiff ℝ 3 v := actual_normalized_heat_contDiff_three d S hd ν hcap hE w η ht
  have hv2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hPos (x : Euclidean d) : 0<v x := actual_word_heat_positive d S hd hHom ν hcap hE w (hMass w) η ht x
  have hHess (x : Euclidean d) (hx : ‖x‖≤2) : ‖rawHessian v x‖≤B := by
    rw [rawHessian_norm_eq_nested d v x hv2.contDiffAt]
    exact (nested_derivative_norms_le_of_iterated v x B (fun n hn => hAll w η hη x hx n hn)).2.2.1
  have hPoint (x : Euclidean d) (hx : x∈K) : energyWeight v x+‖rawHessian v x‖≤9*B+4 := by
    have hxN : ‖x‖≤1 := by simpa only [K,mem_closedBall,dist_zero_right] using hx
    have hGrad : ‖gradient v x‖≤B := by
      change ‖(toDual ℝ (Euclidean d)).symm (fderiv ℝ v x)‖≤B
      rw [LinearIsometryEquiv.norm_map]
      exact (nested_derivative_norms_le_of_iterated v x B (fun n hn => hAll w η hη x (by linarith) n hn)).2.1
    have hHB (y : Euclidean d) (hy : y∈closedBall x 1) : ‖rawHessian v y‖≤B := by
      have hyx : ‖y-x‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hy
      exact hHess y (by linarith [norm_le_norm_sub_add y x])
    have hW := energyWeight_le_of_positive_C2_bounds d v hv2 (fun y => (hPos y).le) x (hPos x)
      B B hBpos.le hBpos.le hGrad hHB
    have hHX := hHess x (by linarith)
    linarith
  have hGradMeas := arbitrary_gradient_measurable d v
  have hN : Measurable (fun x : Euclidean d => ‖gradient v x‖^2) := by fun_prop
  have hf : Measurable (fun x : Euclidean d => energyWeight v x+‖rawHessian v x‖) :=
    (hN.div hv.continuous.measurable).add (arbitrary_rawHessian_norm_measurable d v)
  have hi : IntegrableOn (fun x : Euclidean d => energyWeight v x+‖rawHessian v x‖) K := by
    apply (integrable_const (9*B+4)).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : Euclidean d) 1).measurableSet] with x hx
    have hE0 : 0≤energyWeight v x := pointWeight_nonnegative _ _ (hPos x)
    have hF0 : 0≤energyWeight v x+‖rawHessian v x‖ := add_nonneg hE0 (norm_nonneg _)
    rw [Real.norm_eq_abs,abs_of_nonneg hF0]
    exact hPoint x hx
  refine ⟨hi,?_⟩
  calc
    (∫ x in K,energyWeight v x+‖rawHessian v x‖)≤∫ _x in K,9*B+4 := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [ae_restrict_mem (isCompact_closedBall (0 : Euclidean d) 1).measurableSet] with x hx
      exact hPoint x hx
    _=(9*B+4)*volume.real K := by
      rw [integral_const]
      simp only [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
      ring

end HarmonicMeasure.Annular

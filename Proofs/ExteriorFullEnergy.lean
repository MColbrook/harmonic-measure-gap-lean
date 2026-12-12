module

public import RootExteriorTransition
public import CodedHeatSourceData

@[expose] public section


/-! True O(1) full exterior W+H energy on every fixed bounded exterior
annulus. Every lower/upper transition bound comes from the actual sphere
barrier, radial derivative and heat convergence already checked. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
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

theorem actual_exterior_full_energy_budget (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (R : ℝ) (hR : 1≤R) :
    ∃ M : ℝ,0≤M ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      let E := closedBall (0 : Euclidean d) R\ball (0 : Euclidean d) 1
      IntegrableOn (fun x => energyWeight v x+‖rawHessian v x‖) E ∧
      (∫ x in E,energyWeight v x+‖rawHessian v x‖)≤M := by
  obtain ⟨a,b,G,H,ha,_hb,hG,hH,hTrans⟩ :=
    actual_root_heat_exterior_transition_bounds d S hd hHalf ν hcap hE R hR
  let E : Set (Euclidean d) := closedBall 0 R\ball 0 1
  have hEc : IsCompact E := (isCompact_closedBall (0 : Euclidean d) R).inter_right isOpen_ball.isClosed_compl
  let N : ℝ := G^2/a+H
  have hN0 : 0≤N := by dsimp only [N];positivity
  letI : IsFiniteMeasure (volume.restrict E : Measure (Euclidean d)) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hEc.measure_lt_top⟩
  refine ⟨N*volume.real E,by positivity,?_⟩
  have hSquare : Tendsto (fun ρ : ℝ => ρ^2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : (2 : ℕ)≠0)] using h0.pow 2
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      change 0<ρ at hρ
      exact sq_pos_of_pos hρ
  filter_upwards [hSquare.eventually hTrans,self_mem_nhdsWithin] with ρ hBound hρ
  change 0<ρ at hρ
  dsimp only
  let v : Euclidean d → ℝ := normalizedHeatVacancy d S ν [] (ρ^2)
  have hData := Heat.coded_root_heat_source_data d S hd ν hcap hE (sq_pos_of_pos hρ)
  have hv : ContDiff ℝ ∞ v := hData.1
  have hPos (x : Euclidean d) : 0<v x := hData.2.1 x
  have hN : Measurable (fun x : Euclidean d => ‖gradient v x‖^2) := by
    have hg := Contact.arbitrary_gradient_measurable d v
    fun_prop
  have hf : Measurable (fun x : Euclidean d => energyWeight v x+‖rawHessian v x‖) :=
    (hN.div hv.continuous.measurable).add (Contact.arbitrary_rawHessian_norm_measurable d v)
  have hPoint (x : Euclidean d) (hx : x∈E) : energyWeight v x+‖rawHessian v x‖≤N := by
    have hxLo : 1≤‖x‖ := le_of_not_gt (by simpa only [mem_ball,dist_zero_right] using hx.2)
    have hxHi : ‖x‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hx.1
    obtain ⟨hva,_hGradLo,hGrad,hHess⟩ := hBound x hxLo hxHi
    have hsq : ‖gradient v x‖^2≤G^2 := (sq_le_sq₀ (norm_nonneg _) hG).mpr hGrad
    have hW : energyWeight v x≤G^2/a :=
      (div_le_div_of_nonneg_right hsq (ha.le.trans hva)).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) ha hva)
    exact add_le_add hW hHess
  have hi : IntegrableOn (fun x : Euclidean d => energyWeight v x+‖rawHessian v x‖) E := by
    apply (integrable_const N).mono' hf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hEc.measurableSet] with x hx
    have hW0 : 0≤energyWeight v x := pointWeight_nonnegative _ _ (hPos x)
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hW0 (norm_nonneg _))]
    exact hPoint x hx
  refine ⟨hi,?_⟩
  calc
    (∫ x in E,energyWeight v x+‖rawHessian v x‖)≤∫ _x in E,N := by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [ae_restrict_mem hEc.measurableSet] with x hx
      exact hPoint x hx
    _=N*volume.real E := by
      rw [integral_const]
      simp only [Measure.real_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,smul_eq_mul]
      ring

end HarmonicMeasure.Annular

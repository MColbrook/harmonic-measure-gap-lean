module

public import ExteriorFullEnergy
public import SupportedWeightIntegral

@[expose] public section


/-! True O(1) full weighted energy for every compact cutoff supported off
the open unit ball. It is an actual integrable Bochner bound, derived from
the genuine exterior transition and a literal supporting-set identity. -/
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

theorem actual_exterior_weighted_full_energy_budget (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (weight : Euclidean d → ℝ) (hweight : Measurable weight) (hcweight : HasCompactSupport weight)
    (hweightB : ∀x,0≤weight x ∧ weight x≤1) (hZero : ∀x∈ball (0 : Euclidean d) 1,weight x=0) :
    ∃M : ℝ,0≤M ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      let v := normalizedHeatVacancy d S ν [] (ρ^2)
      Integrable (fun x => weight x*(energyWeight v x+‖rawHessian v x‖)) ∧
      (∫x,weight x*(energyWeight v x+‖rawHessian v x‖))≤M := by
  obtain ⟨R0,hR0⟩ := hcweight.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : Euclidean d => x) (tsupport weight))
  let R : ℝ := |R0|+1
  have hR : 1≤R := by dsimp only [R];linarith [abs_nonneg R0]
  have hSupp : tsupport weight⊆closedBall (0 : Euclidean d) R := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (hR0 x hx).trans ((le_abs_self R0).trans (by dsimp only [R];linarith))
  let E : Set (Euclidean d) := closedBall 0 R\ball 0 1
  have hEmeas : MeasurableSet E := measurableSet_closedBall.diff isOpen_ball.measurableSet
  have hZeroE (x : Euclidean d) (hx : x∉E) : weight x=0 := by
    by_cases hxR : x∈closedBall (0 : Euclidean d) R
    · exact hZero x (by by_contra hn;exact hx ⟨hxR,hn⟩)
    · by_contra hn
      exact hxR (hSupp (subset_tsupport weight (show x∈Function.support weight from hn)))
  obtain ⟨M,hM,hBudget⟩ := actual_exterior_full_energy_budget d S hd hHalf ν hcap hE R hR
  refine ⟨M,hM,?_⟩
  filter_upwards [hBudget,self_mem_nhdsWithin] with ρ hBρ hρ
  change 0<ρ at hρ
  dsimp only
  let v := normalizedHeatVacancy d S ν [] (ρ^2)
  have hPos := (Heat.coded_root_heat_source_data d S hd ν hcap hE (sq_pos_of_pos hρ)).2.1
  have hg0 (x : Euclidean d) : 0≤energyWeight v x+‖rawHessian v x‖ :=
    add_nonneg (pointWeight_nonnegative _ _ (hPos x)) (norm_nonneg _)
  have hWeighted := Contact.supported_weight_integral_le volume E hEmeas
    (fun x => energyWeight v x+‖rawHessian v x‖) weight hg0 hweight hweightB hZeroE hBρ.1
  exact ⟨hWeighted.1,hWeighted.2.trans hBρ.2⟩

end HarmonicMeasure.Annular

module

public import RootExteriorFloor
public import RootExteriorGradient
public import JetNormDifferences
public import JetHessianBridge

@[expose] public section


/-! Genuine uniform exterior transition bounds for actual root heat vacancies.
Every positive lower bound is derived from the true sphere barrier and the
strict radial Newtonian derivative, then transferred through actual C2 heat
convergence. No positivity/gradient/transition estimate is an input. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction HarmonicMeasure.Contact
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

theorem actual_root_heat_exterior_transition_bounds (hd : 3≤d)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (R : ℝ) (hR : 1≤R) :
    ∃ a b M H : ℝ,0<a ∧ 0<b ∧ 0≤M ∧ 0≤H ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),∀ x : Euclidean d,1≤‖x‖ → ‖x‖≤R →
        a≤normalizedHeatVacancy d S ν [] t x ∧
        b≤‖gradient (normalizedHeatVacancy d S ν [] t) x‖ ∧
        ‖gradient (normalizedHeatVacancy d S ν [] t) x‖≤M ∧
        ‖rawHessian (normalizedHeatVacancy d S ν [] t) x‖≤H := by
  obtain ⟨ha,hFloor⟩ := actual_root_vacancy_exterior_lower d S hd hHalf ν hcap hE
  let a₀ : ℝ := (newtonianCapacityOn d S.attractor).toReal⁻¹*(1-(3/4 : ℝ)^(d-2))
  have ha₀ : 0<a₀ := ha
  obtain ⟨b₀,hb₀,hGrad⟩ := actual_root_vacancy_exterior_gradient_lower d S hd hHalf ν R
  obtain ⟨B,hB,hBounds⟩ := actual_root_heat_exterior_uniform_C3 d S hd hHalf ν hcap hE R hR
  refine ⟨a₀/2,b₀/2,B,B,by positivity,by positivity,hB.le,hB.le,?_⟩
  have hLim := actual_root_heat_exterior_C2_zero_limit d S hd hHalf ν hcap hE R hR
  filter_upwards [hLim (a₀/2) (by positivity),hLim (b₀/2) (by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ)<1 by norm_num)] with t htA htB ht
  intro x hxLo hxHi
  let v : Euclidean d → ℝ := normalizedHeatVacancy d S ν [] t
  let u : Euclidean d → ℝ := normalizedCylinderVacancy d S ν []
  have hv : ContDiff ℝ 3 v := actual_normalized_heat_contDiff_three d S hd ν hcap hE [] t ht.1
  have hValue : ‖v x-u x‖≤a₀/2 := by
    rw [value_difference_norm_eq_zero_jet]
    exact htA x hxLo hxHi 0 (by omega)
  have hGradient : ‖gradient v x-gradient u x‖≤b₀/2 := by
    rw [gradient_difference_norm_eq_one_jet]
    exact htB x hxLo hxHi 1 (by omega)
  have hLower : a₀≤u x := hFloor x hxLo
  have hLowerGrad : b₀≤‖gradient u x‖ := hGrad x hxLo hxHi
  have hAll (n : ℕ) (hn : n≤3) : ‖iteratedFDeriv ℝ n v x‖≤B :=
    hBounds t ht.1 ht.2.le x hxLo hxHi n hn
  refine ⟨?_,?_,?_,?_⟩
  · change a₀/2≤v x
    rw [Real.norm_eq_abs] at hValue
    linarith [le_abs_self (v x-u x),neg_le_abs (v x-u x)]
  · change b₀/2≤‖gradient v x‖
    have hT := norm_le_norm_sub_add (gradient u x) (gradient v x)
    rw [norm_sub_rev] at hT
    linarith
  · change ‖gradient v x‖≤B
    change ‖(toDual ℝ (Euclidean d)).symm (fderiv ℝ v x)‖≤B
    rw [LinearIsometryEquiv.norm_map]
    exact (nested_derivative_norms_le_of_iterated v x B hAll).2.1
  · change ‖rawHessian v x‖≤B
    rw [rawHessian_norm_eq_nested d v x (hv.contDiffAt.of_le (by norm_num))]
    exact (nested_derivative_norms_le_of_iterated v x B hAll).2.2.1

end HarmonicMeasure.Annular

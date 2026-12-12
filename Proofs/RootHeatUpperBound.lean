module

public import AnnularHeatFloor

@[expose] public section


/-! A true uniform global upper bound for the literal normalized root heat.
The fixed vacancy bound is integrated against the actual mass-one Gaussian;
the product integrability is established before using the Bochner integral. -/
noncomputable section
open Filter Set MeasureTheory Metric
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

theorem actual_root_heat_uniform_upper (hd : 3≤d)
    (ν : Measure (ℕ→I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃P : ℝ,0<P ∧ ∀t : ℝ,0<t → ∀x,normalizedHeatVacancy d S ν [] t x≤P := by
  obtain ⟨C,hC,hCB⟩ := actual_Uw_fixed_word_global_bound d S hd ν hcap hE []
  refine ⟨C+1,by positivity,?_⟩
  intro t ht x
  have hi := actual_fixed_word_heat_integrand_integrable d S hd ν hcap hE [] t ht x
  have hk := (Heat.kernel_integrable d ht).mul_const C
  have hBound : heatConvolution d (normalizedCylinderVacancy d S ν []) t x≤C := by
    calc
      _≤∫z : Euclidean d,Heat.kernel d t z*C := integral_mono hi hk (fun z =>
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hCB (x-z)))
          (Heat.kernel_pos d ht z).le)
      _=C := by rw [integral_mul_const,Heat.kernel_integral d ht,one_mul]
  exact hBound.trans (by linarith)

end HarmonicMeasure.Annular

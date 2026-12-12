module

public import GaussianMovingTest

@[expose] public section


/-! Weak recovery of the actual finite heat source against the paper's
bounded compact cutoff. Dominated convergence is applied to the literal
Gaussian product probability, not to an assumed approximate-identity field. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem actual_heat_test_mass_tendsto (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (ψ : Ambient d → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) :
    Tendsto (fun ρ : ℝ => ∫ x,ψ x*density d μ (ρ^2) x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x,ψ x ∂μ)) := by
  let ν := μ.prod (standardGaussian d)
  have hnorm (x : Ambient d) : ‖ψ x‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hψn x)]
    exact hψle x
  have hmeas (ρ : ℝ) : AEStronglyMeasurable (fun p => ψ (movingPoint d ρ p)) ν :=
    (hψ.comp (movingPoint_continuous d ρ)).aestronglyMeasurable
  have hzero : Integrable (fun p : Ambient d × Ambient d => ψ p.1) ν :=
    (integrable_const (1 : ℝ)).mono' (hψ.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => hnorm p.1)
  have hzeroInt : (∫ p : Ambient d × Ambient d,ψ p.1 ∂ν)=∫ x,ψ x ∂μ := by
    rw [integral_prod _ hzero]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have hlimit : Tendsto (fun ρ : ℝ => ∫ p,ψ (movingPoint d ρ p) ∂ν)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ p : Ambient d × Ambient d,ψ p.1 ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _p => (1 : ℝ))
    · exact Eventually.of_forall hmeas
    · exact Eventually.of_forall fun ρ => ae_of_all _ fun p => hnorm _
    · exact integrable_const _
    · exact ae_of_all _ fun p => (hψ.tendsto p.1).comp (movingPoint_tendsto_zero d p.1 p.2)
  rw [hzeroInt] at hlimit
  apply hlimit.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  have hprod := integral_density_moving_product_nonneg d μ hρ hψ.measurable hψn
    ((hψ.mul (density_contDiff d μ K hK hμ _).continuous).integrable_of_hasCompactSupport hcψ.mul_right)
  exact hprod.2.symm

end HarmonicMeasure.Heat

module

public import HeatGaussianRepresentation

@[expose] public section


/-! The literal moving Gaussian mark, its cutoff limits, and the real
nonnegative version of the manuscript's Gaussian expectation identity.
Genuine product integrability is derived from the given weighted integral. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

def movingPoint (d : ℕ) (ρ : ℝ) (p : Ambient d × Ambient d) : Ambient d :=
  p.1+(Real.sqrt 2*ρ) • p.2

theorem movingPoint_continuous (d : ℕ) (ρ : ℝ) : Continuous (movingPoint d ρ) := by
  unfold movingPoint
  fun_prop

theorem movingPoint_tendsto_zero (d : ℕ) (y z : Ambient d) :
    Tendsto (fun ρ : ℝ => movingPoint d ρ (y,z)) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
  have h : Continuous (fun ρ : ℝ => y+(Real.sqrt 2*ρ) • z) := by fun_prop
  have ht := (h.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  simpa only [movingPoint,mul_zero,zero_smul,add_zero] using ht

theorem moving_cutoff_eventually_one (d : ℕ) (ψ : Ambient d → ℝ) (y z : Ambient d)
    (hψ : ∀ᶠ x in 𝓝 y,ψ x=1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ψ (movingPoint d ρ (y,z))=1 :=
  (movingPoint_tendsto_zero d y z).eventually hψ

theorem moving_cutoff_eventually_zero (d : ℕ) (ψ : Ambient d → ℝ) (U : Set (Ambient d))
    (hψ : tsupport ψ⊆U) (y z : Ambient d) (hy : y∉closure U) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),ψ (movingPoint d ρ (y,z))=0 := by
  have hn : (closure U)ᶜ∈𝓝 y := isClosed_closure.isOpen_compl.mem_nhds hy
  filter_upwards [(movingPoint_tendsto_zero d y z).eventually hn] with ρ hρ
  by_contra h
  exact hρ (subset_closure (hψ (subset_tsupport ψ (Function.mem_support.mpr h))))

theorem lintegral_density_moving_product (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {ρ : ℝ} (hρ : 0<ρ) {Φ : Ambient d → ℝ≥0∞} (hΦ : Measurable Φ) :
    (∫⁻ x,Φ x*ENNReal.ofReal (density d μ (ρ^2) x))=
      ∫⁻ p,Φ (movingPoint d ρ p) ∂μ.prod (standardGaussian d) := by
  rw [density_gaussian_representation d μ hρ hΦ]
  symm
  exact lintegral_prod _ (hΦ.comp (movingPoint_continuous d ρ).measurable).aemeasurable

theorem integral_density_moving_product_nonneg (d : ℕ)
    (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    {ρ : ℝ} (hρ : 0<ρ) {Φ : Ambient d → ℝ}
    (hΦ : Measurable Φ) (hΦn : ∀ x,0≤Φ x)
    (hi : Integrable (fun x => Φ x*density d μ (ρ^2) x)) :
    Integrable (fun p => Φ (movingPoint d ρ p)) (μ.prod (standardGaussian d)) ∧
      (∫ x,Φ x*density d μ (ρ^2) x)=
        ∫ p,Φ (movingPoint d ρ p) ∂μ.prod (standardGaussian d) := by
  have hfn (x : Ambient d) : 0≤density d μ (ρ^2) x := by
    unfold density
    exact integral_nonneg fun y => (kernel_pos d (sq_pos_of_pos hρ) (x-y)).le
  have hm : Measurable (fun p => Φ (movingPoint d ρ p)) :=
    hΦ.comp (movingPoint_continuous d ρ).measurable
  have hnon : ∀ᵐ p ∂μ.prod (standardGaussian d),0≤Φ (movingPoint d ρ p) := ae_of_all _ fun p => hΦn _
  have he : (∫⁻ p,ENNReal.ofReal (Φ (movingPoint d ρ p)) ∂μ.prod (standardGaussian d))=
      ENNReal.ofReal (∫ x,Φ x*density d μ (ρ^2) x) := by
    rw [←lintegral_density_moving_product d μ hρ hΦ.ennreal_ofReal]
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => mul_nonneg (hΦn x) (hfn x))]
    apply lintegral_congr_ae
    exact ae_of_all _ fun x => (ENNReal.ofReal_mul (hΦn x)).symm
  have hprod : Integrable (fun p => Φ (movingPoint d ρ p)) (μ.prod (standardGaussian d)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hnon).mp
    rw [he]
    exact ENNReal.ofReal_ne_top
  refine ⟨hprod,?_⟩
  have hh : ENNReal.ofReal (∫ p,Φ (movingPoint d ρ p) ∂μ.prod (standardGaussian d))=
      ENNReal.ofReal (∫ x,Φ x*density d μ (ρ^2) x) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod hnon]
    exact he
  have hreal := congrArg ENNReal.toReal hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon),
    ENNReal.toReal_ofReal (integral_nonneg fun x => mul_nonneg (hΦn x) (hfn x))] using hreal.symm

end HarmonicMeasure.Heat

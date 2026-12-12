module

public import NewtonianHeatGram
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section


/-! Genuine finite-energy Cauchy–Schwarz from the literal heat Gram formula.
The heat densities are actual elements of L2(dt dz), proved from their
actual Newtonian energies. No H1 field, energy inequality, or positive
definiteness assumption is supplied as a defining property of a measure. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential
open HarmonicMeasure.Heat

def newtonianHeatMeasure (d : ℕ) : Measure (ℝ × Euclidean d) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

def newtonianHeatDensity (d : ℕ) (μ : Measure (Euclidean d)) (p : ℝ × Euclidean d) : ℝ :=
  density d μ (p.1 / 2) p.2

theorem newtonianHeatDensity_measurable (d : ℕ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ] :
    Measurable (newtonianHeatDensity d μ) :=
  (density_joint_measurable d μ).comp ((measurable_fst.div_const 2).prodMk measurable_snd)

theorem newtonianHeatDensity_nonneg_ae (d : ℕ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ] :
    ∀ᵐ p ∂newtonianHeatMeasure d, 0 ≤ newtonianHeatDensity d μ p := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_le measurable_const (newtonianHeatDensity_measurable d μ))).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hhalf : 0 < t / 2 := div_pos ht0 (by norm_num)
  exact ae_of_all _ fun x => integral_nonneg (fun y => (kernel_pos d hhalf (x - y)).le)

theorem newtonianMixedEnergy_eq_lintegral_heatDensityProduct (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    newtonianMixedEnergy d μ ν = ∫⁻ p, ENNReal.ofReal (newtonianHeatDensity d μ p) *
      ENNReal.ofReal (newtonianHeatDensity d ν p) ∂newtonianHeatMeasure d := by
  rw [newtonianMixedEnergy_eq_heat_gram d hd μ ν]
  have hm := (newtonianHeatDensity_measurable d μ).ennreal_ofReal.mul
    (newtonianHeatDensity_measurable d ν).ennreal_ofReal
  exact (lintegral_prod _ hm.aemeasurable).symm

theorem newtonianEnergy_eq_lintegral_heatDensitySq (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ] :
    newtonianEnergy d μ = ∫⁻ p, ENNReal.ofReal (newtonianHeatDensity d μ p ^ 2)
      ∂newtonianHeatMeasure d := by
  rw [←newtonianMixedEnergy_self, newtonianMixedEnergy_eq_lintegral_heatDensityProduct d hd μ μ]
  apply lintegral_congr_ae
  filter_upwards [newtonianHeatDensity_nonneg_ae d μ] with p hp
  rw [pow_two, ENNReal.ofReal_mul hp]

theorem newtonianHeatDensity_memLp_two (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hI : newtonianEnergy d μ ≠ ⊤) :
    MemLp (newtonianHeatDensity d μ) 2 (newtonianHeatMeasure d) := by
  have hm : AEStronglyMeasurable (newtonianHeatDensity d μ) (newtonianHeatMeasure d) :=
    (newtonianHeatDensity_measurable d μ).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  refine ⟨hm.pow 2, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => sq_nonneg _)).mpr ?_⟩
  rw [←newtonianEnergy_eq_lintegral_heatDensitySq d hd μ]
  exact lt_top_iff_ne_top.mpr hI

theorem integral_mul_eq_inner_toLp_real {X : Type*} [MeasurableSpace X] (σ : Measure X)
    {f g : X → ℝ} (hf : MemLp f 2 σ) (hg : MemLp g 2 σ) :
    (∫ x, f x * g x ∂σ) = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf, MemLp.coeFn_toLp hg] with x hx hy
  rw [hx, hy, Real.inner_apply]

theorem norm_sq_toLp_real_eq_integral_sq {X : Type*} [MeasurableSpace X] (σ : Measure X)
    {f : X → ℝ} (hf : MemLp f 2 σ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂σ := by
  rw [←real_inner_self_eq_norm_sq, ←integral_mul_eq_inner_toLp_real σ hf hf]
  simp only [pow_two]

theorem newtonianMixedEnergy_eq_ofReal_inner_heatDensity (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hIμ : newtonianEnergy d μ ≠ ⊤) (hIν : newtonianEnergy d ν ≠ ⊤) :
    newtonianMixedEnergy d μ ν = ENNReal.ofReal
      (inner ℝ ((newtonianHeatDensity_memLp_two d hd μ hIμ).toLp (newtonianHeatDensity d μ))
        ((newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν))) := by
  have hμ := newtonianHeatDensity_memLp_two d hd μ hIμ
  have hν := newtonianHeatDensity_memLp_two d hd ν hIν
  have hi : Integrable (fun p => newtonianHeatDensity d μ p * newtonianHeatDensity d ν p)
      (newtonianHeatMeasure d) := memLp_one_iff_integrable.mp (hμ.mul hν)
  have hnonneg : ∀ᵐ p ∂newtonianHeatMeasure d,
      0 ≤ newtonianHeatDensity d μ p * newtonianHeatDensity d ν p := by
    filter_upwards [newtonianHeatDensity_nonneg_ae d μ, newtonianHeatDensity_nonneg_ae d ν]
      with p hp hq
    exact mul_nonneg hp hq
  rw [newtonianMixedEnergy_eq_lintegral_heatDensityProduct d hd μ ν,
    ←integral_mul_eq_inner_toLp_real (newtonianHeatMeasure d) hμ hν,
    ofReal_integral_eq_lintegral_ofReal hi hnonneg]
  apply lintegral_congr_ae
  filter_upwards [newtonianHeatDensity_nonneg_ae d μ] with p hp
  rw [ENNReal.ofReal_mul hp]

theorem newtonianEnergy_eq_ofReal_norm_heatDensity_sq (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (hI : newtonianEnergy d μ ≠ ⊤) :
    newtonianEnergy d μ = ENNReal.ofReal
      (‖(newtonianHeatDensity_memLp_two d hd μ hI).toLp (newtonianHeatDensity d μ)‖ ^ 2) := by
  rw [←newtonianMixedEnergy_self, newtonianMixedEnergy_eq_ofReal_inner_heatDensity d hd μ μ hI hI,
    real_inner_self_eq_norm_sq]

theorem newtonianMixedEnergy_ne_top_of_finite_energy (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hIμ : newtonianEnergy d μ ≠ ⊤) (hIν : newtonianEnergy d ν ≠ ⊤) :
    newtonianMixedEnergy d μ ν ≠ ⊤ := by
  rw [newtonianMixedEnergy_eq_ofReal_inner_heatDensity d hd μ ν hIμ hIν]
  exact ENNReal.ofReal_ne_top

theorem newtonianMixedEnergy_sq_le (d : ℕ) (hd : 3 ≤ d)
    (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hIμ : newtonianEnergy d μ ≠ ⊤) (hIν : newtonianEnergy d ν ≠ ⊤) :
    newtonianMixedEnergy d μ ν ^ 2 ≤ newtonianEnergy d μ * newtonianEnergy d ν := by
  let A := (newtonianHeatDensity_memLp_two d hd μ hIμ).toLp (newtonianHeatDensity d μ)
  let B := (newtonianHeatDensity_memLp_two d hd ν hIν).toLp (newtonianHeatDensity d ν)
  have hnonneg : 0 ≤ inner ℝ A B := by
    rw [←integral_mul_eq_inner_toLp_real (newtonianHeatMeasure d)]
    apply integral_nonneg_of_ae
    filter_upwards [newtonianHeatDensity_nonneg_ae d μ, newtonianHeatDensity_nonneg_ae d ν]
      with p hp hq
    exact mul_nonneg hp hq
  have hs : inner ℝ A B ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 := by
    calc
      _ = |inner ℝ A B| ^ 2 := (sq_abs _).symm
      _ ≤ (‖A‖ * ‖B‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm A B) 2
      _ = _ := mul_pow _ _ 2
  rw [newtonianMixedEnergy_eq_ofReal_inner_heatDensity d hd μ ν hIμ hIν,
    newtonianEnergy_eq_ofReal_norm_heatDensity_sq d hd μ hIμ,
    newtonianEnergy_eq_ofReal_norm_heatDensity_sq d hd ν hIν]
  rw [←ENNReal.ofReal_pow hnonneg, ←ENNReal.ofReal_mul (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hs


end HarmonicMeasure.Potential

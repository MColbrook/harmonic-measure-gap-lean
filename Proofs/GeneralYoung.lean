module

public import RootReusedLp
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section


/-!
# Vector-valued Young estimates without compact support of the kernel

The Minkowski argument is an adaptation of the already attributed
`BMCompactReuse.integral_minkowski` in Murat Akman's MIT-licensed port,
upstream commit e2a5ea98194ce82d5828af6a5d0651c001d30e9b. Its proof works
for a Banach-valued integrand and does not use a separate fibre-integrability
hypothesis: the unconditional inequality for a Bochner integral suffices.
The genuine ENNReal Minkowski theorem is reused unchanged.

The resulting Young estimate requires an actual nonnegative integrable kernel
of integral one, rather than a compact-support surrogate for a Gaussian.
-/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal Convolution

namespace HarmonicMeasure.Potential

theorem eLpNorm_integral_le_lintegral_eLpNorm
    {X Y F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (f : X → Y → F)
    (hm : AEStronglyMeasurable (Function.uncurry f) (μ.prod ν)) :
    eLpNorm (fun x => ∫ y, f x y ∂ν) p μ ≤
      ∫⁻ y, eLpNorm (fun x => f x y) p μ ∂ν := by
  have hsec : ∀ᵐ y ∂ν, AEStronglyMeasurable (fun x => f x y) μ := hm.prodMk_right
  have hint : AEStronglyMeasurable (fun x => ∫ y, f x y ∂ν) μ := hm.integral_prod_right'
  by_cases hpone : p = 1
  · subst p
    rw [eLpNorm_one_eq_lintegral_enorm hint]
    calc
      _ ≤ ∫⁻ x, ∫⁻ y, ‖f x y‖ₑ ∂ν ∂μ :=
        lintegral_mono fun x => enorm_integral_le_lintegral_enorm (f x)
      _ = ∫⁻ y, ∫⁻ x, ‖f x y‖ₑ ∂μ ∂ν := lintegral_lintegral_swap hm.enorm
      _ = _ := by
        apply lintegral_congr_ae
        filter_upwards [hsec] with y hy
        exact (eLpNorm_one_eq_lintegral_enorm hy).symm
  by_cases htop : (∫⁻ y, eLpNorm (fun x => f x y) p μ ∂ν) = ⊤
  · rw [htop]
    exact le_top
  have hpgt : 1 < p := lt_of_le_of_ne hp (Ne.symm hpone)
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hpgt
  have hpeq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hptop
  have henorm : (∫⁻ y, eLpNorm (fun x => ‖f x y‖ₑ) p μ ∂ν) =
      ∫⁻ y, eLpNorm (fun x => f x y) p μ ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hsec] with y hy
    exact eLpNorm_enorm (fun x => f x y) hy
  have hb : (∫⁻ y, eLpNorm (fun x => ‖f x y‖ₑ) (ENNReal.ofReal p.toReal) μ ∂ν) < ⊤ := by
    rw [hpeq, henorm]
    exact lt_top_iff_ne_top.mpr htop
  have h := BMCompactReuse.lintegral_minkowski μ ν hq
    (fun x y => ‖f x y‖ₑ) hm.enorm hb
  rw [hpeq, henorm] at h
  refine le_trans ?_ h
  apply eLpNorm_mono_enorm hint
  intro x
  simpa only [enorm_eq_self] using enorm_integral_le_lintegral_enorm (f x)

theorem eLpNorm_convolution_le_of_integrable_unit
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρi : Integrable ρ volume)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    eLpNorm (ρ ⋆[lsmul ℝ ℝ, volume] f) p volume ≤ eLpNorm f p volume := by
  let G := fun x y => ρ y • f (x - y)
  have hm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
    exact (hρi.aestronglyMeasurable.convolution_integrand
      (μ := volume) (lsmul ℝ ℝ) hf.aestronglyMeasurable).congr
      (Eventually.of_forall fun _ => rfl)
  have h := eLpNorm_integral_le_lintegral_eLpNorm volume volume hp hptop G hm
  change eLpNorm (ρ ⋆[lsmul ℝ ℝ, volume] f) p volume ≤ _ at h
  refine h.trans_eq ?_
  have he (y) : eLpNorm (fun x => G x y) p volume =
      ENNReal.ofReal (ρ y) * eLpNorm f p volume := by
    change eLpNorm ((ρ y) • (fun x => f (x - y))) p volume = _
    rw [eLpNorm_const_smul]
    have hn : ‖ρ y‖ₑ = ENNReal.ofReal (ρ y) := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hρ0 y)]
    rw [hn]
    congr 1
    exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
      (measurePreserving_sub_right volume y)
  simp_rw [he]
  rw [lintegral_mul_const' _ _ hf.eLpNorm_ne_top,
    ←ofReal_integral_eq_lintegral_ofReal hρi (Eventually.of_forall hρ0),
    hρ1, ENNReal.ofReal_one, one_mul]

theorem memLp_convolution_of_integrable_unit
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρi : Integrable ρ volume)
    (hρ0 : ∀ y, 0 ≤ ρ y) (hρ1 : ∫ y, ρ y = 1)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : MemLp f p volume) :
    MemLp (ρ ⋆[lsmul ℝ ℝ, volume] f) p volume := by
  exact (eLpNorm_convolution_le_of_integrable_unit hp hptop hρi hρ0 hρ1 hf).trans_lt
    hf.eLpNorm_lt_top


end HarmonicMeasure.Potential

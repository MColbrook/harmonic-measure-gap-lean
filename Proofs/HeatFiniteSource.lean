module

public import EuclideanHeatKernel
public import HeatKernelComparison
public import HarmonicMeasure.CompactSmoothIntegral

@[expose] public section


/-! The actual heat regularization of a finite compactly carried source.
Smoothness, positivity and derivative formulas are proved from the literal
Gaussian integral, rather than supplied as a PDE prerequisite record. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Heat

def density (d : ℕ) (μ : Measure (Ambient d)) (t : ℝ) (x : Ambient d) : ℝ :=
  ∫ y,kernel d t (x-y) ∂μ

theorem density_integrand_integrable (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) (t : ℝ) (x : Ambient d) :
    Integrable (fun y => kernel d t (x-y)) μ :=
  integrable_continuous_of_compact_carried μ K hK hμ
    ((kernel_contDiff d t).continuous.comp (continuous_const.sub continuous_id))

theorem density_contDiff (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) (t : ℝ) :
    ContDiff ℝ ∞ (density d μ t) := by
  have hF : ContDiff ℝ ∞ (fun p : Ambient d × Ambient d => kernel d t (p.1-p.2)) :=
    (kernel_contDiff d t).comp (contDiff_fst.sub contDiff_snd)
  exact contDiff_infty_integral_of_compact_carried μ K hK hμ hF

theorem density_pos (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    (hmass : 0<μ univ) {t : ℝ} (ht : 0<t) (x : Ambient d) : 0<density d μ t x := by
  unfold density
  rw [integral_pos_iff_support_of_nonneg (fun y => (kernel_pos d ht (x-y)).le)
    (density_integrand_integrable d μ K hK hμ t x)]
  have hs : Function.support (fun y => kernel d t (x-y))=univ := by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (kernel_pos d ht (x-y)).ne'
  rwa [hs]

theorem density_le_mass_prefactor (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0)
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    density d μ t x≤(μ univ).toReal*(4*Real.pi*t)^(-(d : ℝ)/2) := by
  calc
    _≤∫ _y : Ambient d,(4*Real.pi*t)^(-(d : ℝ)/2) ∂μ :=
      integral_mono (density_integrand_integrable d μ K hK hμ t x) (integrable_const _)
        (fun y => kernel_le_prefactor d ht (x-y))
    _ = _ := by simp [integral_const,measureReal_def]

theorem density_hasFDerivAt (d : ℕ) (μ : Measure (Ambient d)) [IsFiniteMeasure μ]
    (K : Set (Ambient d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) (t : ℝ) (x : Ambient d) :
    HasFDerivAt (density d μ t)
      (∫ y, (-(1/(2*t))*kernel d t (x-y)) • innerSL ℝ (x-y) ∂μ) x := by
  let F : Ambient d × Ambient d → ℝ := fun p => kernel d t (p.1-p.2)
  have hF : ContDiff ℝ 1 F := (kernel_contDiff d t).of_le (by simp) |>.comp (contDiff_fst.sub contDiff_snd)
  have hPart (y : Ambient d) : firstPartial F (x,y)=
      (-(1/(2*t))*kernel d t (x-y)) • innerSL ℝ (x-y) := by
    have hSub : HasFDerivAt (fun p : Ambient d × Ambient d => p.1-p.2)
        (ContinuousLinearMap.fst ℝ (Ambient d) (Ambient d)-ContinuousLinearMap.snd ℝ (Ambient d) (Ambient d)) (x,y) :=
      hasFDerivAt_fst.sub hasFDerivAt_snd
    have hTot : HasFDerivAt F
        (((-(1/(2*t))*kernel d t (x-y)) • innerSL ℝ (x-y)) ∘L
          (ContinuousLinearMap.fst ℝ (Ambient d) (Ambient d)-ContinuousLinearMap.snd ℝ (Ambient d) (Ambient d))) (x,y) :=
      by
        simpa only [F,Function.comp_def] using (kernel_hasFDerivAt d t (x-y)).comp (x,y) hSub
    unfold firstPartial
    rw [hTot.fderiv]
    ext a
    simp
  have hh := hasFDerivAt_integral_of_compact_carried μ K hK hμ hF x
  exact hh.congr_fderiv (integral_congr_ae (ae_of_all _ hPart))

end HarmonicMeasure.Heat

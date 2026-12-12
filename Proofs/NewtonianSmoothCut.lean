module

public import NewtonianClassical
public import DirichletCutoff
public import HarmonicMeasure.CompactSmoothIntegral

@[expose] public section


/-! A genuine globally smooth Newtonian profile, zero near the pole and
identical to the literal Newtonian profile outside the cutoff ball.
Attribution: the existing MIT Akman derivative/cutoff port is reused by
NewtonianClassical and DirichletCutoff; Mathlib supplies norm/rpow smoothness. -/
noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff Topology
namespace HarmonicMeasure.Potential

def cutNewtonianProfile (d : ℕ) (δ : ℝ) (z : Euclidean d) : ℝ :=
  (1-dirichletCutoff d δ z)*newtonianFundamental d z

theorem newtonianFundamental_contDiffAt (d : ℕ) (z : Euclidean d) (hz : z≠0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (newtonianFundamental d) z := by
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Euclidean d => ‖y‖^(2-(d : ℝ))) z :=
    (contDiffAt_norm ℝ hz).rpow_const_of_ne (norm_ne_zero_iff.mpr hz)
  exact contDiffAt_const.mul hp

theorem cutNewtonianProfile_nonnegative (d : ℕ) (δ : ℝ) (z : Euclidean d) :
    0≤cutNewtonianProfile d δ z :=
  mul_nonneg (sub_nonneg.mpr (dirichletCutoff_bounds d δ z).2)
    (newtonianFundamental_nonneg d z)

theorem cutNewtonianProfile_zero_inner (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (z : Euclidean d) (hz : ‖z‖≤δ) : cutNewtonianProfile d δ z=0 := by
  unfold cutNewtonianProfile
  rw [dirichletCutoff_eq_one d hδ hz,sub_self,zero_mul]

theorem cutNewtonianProfile_eq_outer (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (z : Euclidean d) (hz : 2*δ≤‖z‖) : cutNewtonianProfile d δ z=newtonianFundamental d z := by
  unfold cutNewtonianProfile
  rw [dirichletCutoff_eq_zero d hδ hz,sub_zero,one_mul]

theorem cutNewtonianProfile_contDiff (d : ℕ) {δ : ℝ} (hδ : 0<δ) :
    ContDiff ℝ (⊤ : ℕ∞) (cutNewtonianProfile d δ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z=0
  · subst z
    have he : cutNewtonianProfile d δ=ᶠ[𝓝 (0 : Euclidean d)] (fun _ => 0) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Euclidean d) hδ] with y hy
      have hn : ‖y‖<δ := by simpa only [Metric.mem_ball,dist_zero_right] using hy
      exact cutNewtonianProfile_zero_inner d hδ y hn.le
    exact (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : Euclidean d => (0 : ℝ)) 0).congr_of_eventuallyEq he
  · exact (contDiffAt_const.sub (dirichletCutoff_contDiff d δ).contDiffAt).mul
      (newtonianFundamental_contDiffAt d z hz)

def cutNewtonianPotential (d : ℕ) (δ : ℝ) (μ : Measure (Euclidean d)) (x : Euclidean d) : ℝ :=
  ∫ y,cutNewtonianProfile d δ (x-y) ∂μ

theorem cutNewtonianPotential_contDiff (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ=0) :
    ContDiff ℝ (⊤ : ℕ∞) (cutNewtonianPotential d δ μ) := by
  unfold cutNewtonianPotential
  apply HarmonicMeasure.contDiff_infty_integral_of_compact_carried μ K hK hμ
    (F := fun p : Euclidean d × Euclidean d => cutNewtonianProfile d δ (p.1-p.2))
  exact (cutNewtonianProfile_contDiff d hδ).comp (contDiff_fst.sub contDiff_snd)

theorem cutNewtonianPotential_uniform_bound (d : ℕ) {δ : ℝ} (hδ : 0<δ)
    (A K : Set (Euclidean d)) (hA : IsCompact A) (hK : IsCompact K) :
    ∃ C : ℝ,0<C ∧ ∀ (μ : Measure (Euclidean d)),IsProbabilityMeasure μ → μ Kᶜ=0 →
      ∀ x∈A,‖cutNewtonianPotential d δ μ x‖≤C := by
  have hF : Continuous (fun p : Euclidean d × Euclidean d => cutNewtonianProfile d δ (p.1-p.2)) :=
    ((cutNewtonianProfile_contDiff d hδ).comp (contDiff_fst.sub contDiff_snd)).continuous
  obtain ⟨B,hB⟩ := (hA.prod hK).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨|B|+1,by positivity,?_⟩
  intro μ hprob hμ x hx
  letI : IsProbabilityMeasure μ := hprob
  have hi : Integrable (fun y => cutNewtonianProfile d δ (x-y)) μ :=
    HarmonicMeasure.integrable_continuous_of_compact_carried μ K hK hμ
      ((cutNewtonianProfile_contDiff d hδ).continuous.comp (continuous_const.sub continuous_id))
  have hb : ∀ᵐ y ∂μ,‖cutNewtonianProfile d δ (x-y)‖≤|B|+1 := by
    filter_upwards [show ∀ᵐ y ∂μ,y∈K from ae_iff.mpr hμ] with y hy
    exact (hB (x,y) ⟨hx,hy⟩).trans (by linarith [le_abs_self B])
  calc
    ‖cutNewtonianPotential d δ μ x‖≤∫ y,‖cutNewtonianProfile d δ (x-y)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _≤∫ _y,|B|+1 ∂μ := integral_mono_ae hi.norm (integrable_const _) hb
    _=|B|+1 := by simp

end HarmonicMeasure.Potential

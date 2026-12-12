module

public import GaussianWeakGradient
public import CutoffBoundaryFlux
public import BoundedEquilibriumSource

@[expose] public section


/-! Actual heat-tail testing of the genuine source equation.
The test is the actual smooth positive-time potential times an expanding
compact cutoff. Its boundary flux is removed by the proved far-field/L2
estimate, and every split integral is proved integrable. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Heat BMCompactPDE
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential

theorem integrable_inner_of_memLp_two {d : ℕ} {g h : Euclidean d → Euclidean d}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    Integrable (fun x => inner ℝ (g x) (h x)) := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (hh.toLp h)).congr
  filter_upwards [MemLp.coeFn_toLp hg, MemLp.coeFn_toLp hh] with x hx hy
  rw [hx, hy]

theorem integral_regularizedPotential_eq_weakGradient_pairing
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (hU : ∀ x, newtonianPotential d μ x ≤ 1)
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    (hw : HasWeakGradientOn univ (fun x => (newtonianPotential d μ x).toReal) g)
    (hsource : ∀ φ : Euclidean d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x))
    {t : ℝ} (ht : 0 < t) :
    (∫ x, (regularizedPotential d μ t x).toReal ∂μ) =
      ∫ x, inner ℝ (g x) (gradient (fun y => (regularizedPotential d μ t y).toReal) x) := by
  let v : Euclidean d → ℝ := fun x => (regularizedPotential d μ t x).toReal
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := regularizedPotential_contDiff d hd μ ht K hK hμ
  have hvg : MemLp (gradient v) 2 volume := memLp_gradient_regularizedPotential d hd μ hU hg hw ht
  have hvi : Integrable v μ := integrable_continuous_of_compact_carried μ K hK hμ hv.continuous
  have hdom (x : Euclidean d) : ‖v x‖ ≤ (newtonianPotential d μ x).toReal := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (hU x))
      (regularizedPotential_le d hd μ ht.le x)
  have hmain : Integrable (fun x => inner ℝ (g x) (gradient v x)) :=
    integrable_inner_of_memLp_two hg hvg
  have hfield (n : ℕ) : MemLp
      (fun x => v x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) 2 volume := by
    have hc : HasCompactSupport (gradient (dirichletCutoff d ((n : ℝ) + 1))) :=
      BMCompactCapacityV2.gradient_hasCompactSupport
        (dirichletCutoff_hasCompactSupport d (by positivity))
    have hcomp : HasCompactSupport
        (fun x => v x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right v _)
    exact (hv.continuous.smul (BMCompactCapacityV2.continuous_gradient_of_contDiff
      (dirichletCutoff_contDiff d _))).memLp_of_hasCompactSupport hcomp
  have hEq (n : ℕ) :
      (∫ x, v x * dirichletCutoff d ((n : ℝ) + 1) x ∂μ) =
        (∫ x, inner ℝ (g x) (v x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x)) +
          (∫ x, inner ℝ (g x) (gradient v x) * dirichletCutoff d ((n : ℝ) + 1) x) := by
    let η := dirichletCutoff d ((n : ℝ) + 1)
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := dirichletCutoff_contDiff d _
    have hηc : HasCompactSupport η :=
      dirichletCutoff_hasCompactSupport d (R := (n : ℝ) + 1) (by positivity)
    have hc : HasCompactSupport (fun x => v x * η x) := hηc.mul_left
    have hB := integrable_inner_of_memLp_two hg (hfield n)
    have hM : Integrable (fun x => inner ℝ (g x) (gradient v x) * η x) :=
      hmain.mul_bdd hη.continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (dirichletCutoff_bounds d _ x).1]
        exact (dirichletCutoff_bounds d _ x).2)
    calc
      _ = ∫ x, inner ℝ (g x) (gradient (fun y => v y * η y) x) :=
        hsource _ (hv.mul hη) hc
      _ = ∫ x, inner ℝ (g x) (v x • gradient η x) + inner ℝ (g x) (gradient v x) * η x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change inner ℝ (g x) (gradient (fun y => v y * η y) x) =
            inner ℝ (g x) (v x • gradient η x) + inner ℝ (g x) (gradient v x) * η x
          rw [gradient_fun_mul_actual (hv.differentiable (by simp) x)
            (hη.differentiable (by simp) x)]
          simp only [inner_add_right, real_inner_smul_right]
          ring
      _ = _ := integral_add hB hM
  have hleft := tendsto_integral_mul_dirichletCutoff hvi
  have hboundary := tendsto_cutoff_boundary_flux_zero_of_compact_source d hd μ K hK hμ hg
    (fun _ => v) (fun _ => hv.continuous) (fun _ => hdom)
  have hright := hboundary.add (tendsto_integral_mul_dirichletCutoff hmain)
  have heq := tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall hEq)) hright
  simpa only [zero_add] using heq


end HarmonicMeasure.Potential

module

public import HeatEnergyPairing

@[expose] public section


/-! The genuine compact-test source equation extends to an actual smooth test
whose value and gradient are in L2 and whose value is source-integrable.
The noncompact equation is derived using actual expanding cutoffs and L2
Cauchy–Schwarz; it is not inserted into a source structure as a premise. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem tendsto_cutoff_boundary_flux_zero_of_memLp_two {d : ℕ}
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    {φ : Euclidean d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφm : MemLp φ 2 volume) :
    Tendsto (fun n : ℕ => ∫ x,
      inner ℝ (g x) (φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x))
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := exists_dirichletCutoff_gradient_bound d
  have hgrad (n : ℕ) (x : Euclidean d) :
      ‖gradient (dirichletCutoff d ((n : ℝ) + 1)) x‖ ≤ B := by
    apply (hb _ (by positivity) x).trans
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by nlinarith)
  have hfield (n : ℕ) : MemLp
      (fun x => φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) 2 volume := by
    have hc : HasCompactSupport (gradient (dirichletCutoff d ((n : ℝ) + 1))) :=
      BMCompactCapacityV2.gradient_hasCompactSupport
        (dirichletCutoff_hasCompactSupport d (by positivity))
    have hcomp : HasCompactSupport
        (fun x => φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right φ _)
    exact (hφ.continuous.smul (BMCompactCapacityV2.continuous_gradient_of_contDiff
      (dirichletCutoff_contDiff d _))).memLp_of_hasCompactSupport hcomp
  apply tendsto_integral_inner_zero_of_energy_zero hg hfield
  have hi := (memLp_two_iff_integrable_sq_norm hφ.continuous.aestronglyMeasurable).mp hφm
  have hlim : Tendsto (fun n : ℕ =>
      ∫ x, ‖φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x‖ ^ 2)
      atTop (𝓝 (∫ _x : Euclidean d, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ ^ 2 * B ^ 2)
    · exact Eventually.of_forall fun n =>
        ((hφ.continuous.smul (BMCompactCapacityV2.continuous_gradient_of_contDiff
          (dirichletCutoff_contDiff d _))).norm.pow 2).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hgrad n x) 2)
          (sq_nonneg _)
    · exact hi.mul_const (B ^ 2)
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((eventually_gradient_dirichletCutoff_zero d x).mono fun n hn => by
          change (0 : ℝ) = ‖φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x‖ ^ 2
          rw [hn, smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)])
  simpa only [integral_zero] using hlim

theorem integral_source_noncompact_test {d : ℕ} (μ : Measure (Euclidean d))
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    (hsource : ∀ ψ : Euclidean d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      (∫ x, ψ x ∂μ) = ∫ x, inner ℝ (g x) (gradient ψ x))
    {φ : Euclidean d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφi : Integrable φ μ) (hφm : MemLp φ 2 volume)
    (hφg : MemLp (gradient φ) 2 volume) :
    (∫ x, φ x ∂μ) = ∫ x, inner ℝ (g x) (gradient φ x) := by
  have hmain := integrable_inner_of_memLp_two hg hφg
  have hfield (n : ℕ) : MemLp
      (fun x => φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) 2 volume := by
    have hc : HasCompactSupport (gradient (dirichletCutoff d ((n : ℝ) + 1))) :=
      BMCompactCapacityV2.gradient_hasCompactSupport
        (dirichletCutoff_hasCompactSupport d (by positivity))
    have hcomp : HasCompactSupport
        (fun x => φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right φ _)
    exact (hφ.continuous.smul (BMCompactCapacityV2.continuous_gradient_of_contDiff
      (dirichletCutoff_contDiff d _))).memLp_of_hasCompactSupport hcomp
  have hEq (n : ℕ) :
      (∫ x, φ x * dirichletCutoff d ((n : ℝ) + 1) x ∂μ) =
        (∫ x, inner ℝ (g x) (φ x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x)) +
          (∫ x, inner ℝ (g x) (gradient φ x) * dirichletCutoff d ((n : ℝ) + 1) x) := by
    let η := dirichletCutoff d ((n : ℝ) + 1)
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := dirichletCutoff_contDiff d _
    have hηc : HasCompactSupport η :=
      dirichletCutoff_hasCompactSupport d (R := (n : ℝ) + 1) (by positivity)
    have hc : HasCompactSupport (fun x => φ x * η x) := hηc.mul_left
    have hB := integrable_inner_of_memLp_two hg (hfield n)
    have hM : Integrable (fun x => inner ℝ (g x) (gradient φ x) * η x) :=
      hmain.mul_bdd hη.continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (dirichletCutoff_bounds d _ x).1]
        exact (dirichletCutoff_bounds d _ x).2)
    calc
      _ = ∫ x, inner ℝ (g x) (gradient (fun y => φ y * η y) x) :=
        hsource _ (hφ.mul hη) hc
      _ = ∫ x, inner ℝ (g x) (φ x • gradient η x) + inner ℝ (g x) (gradient φ x) * η x := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change inner ℝ (g x) (gradient (fun y => φ y * η y) x) =
            inner ℝ (g x) (φ x • gradient η x) + inner ℝ (g x) (gradient φ x) * η x
          rw [gradient_fun_mul_actual (hφ.differentiable (by simp) x)
            (hη.differentiable (by simp) x)]
          simp only [inner_add_right, real_inner_smul_right]
          ring
      _ = _ := integral_add hB hM
  have hleft := tendsto_integral_mul_dirichletCutoff hφi
  have hright := (tendsto_cutoff_boundary_flux_zero_of_memLp_two hg hφ hφm).add
    (tendsto_integral_mul_dirichletCutoff hmain)
  have heq := tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hEq)) hright
  simpa only [zero_add] using heq


end HarmonicMeasure.Potential

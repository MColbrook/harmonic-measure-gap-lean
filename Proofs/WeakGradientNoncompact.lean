module

public import DirichletCutoffLimit
public import RootSobolevMultiplier

@[expose] public section


/-! Extending an actual global weak-gradient equation to genuinely noncompact
smooth tests with integrable value, integrable gradient and L2 value.
The extension is proved by the actual compact cutoffs and their checked L1
limits; no noncompact integration-by-parts identity is assumed. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential
open BMCompactPDE

theorem integral_weakGradient_noncompact {d : ℕ}
    {u : FluxSpace d → ℝ} {g : FluxSpace d → FluxSpace d}
    (hum : Measurable u) {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x, ‖u x‖ ≤ B)
    (hg : MemLp g 2 volume) (hw : HasWeakGradientOn univ u g)
    {φ : FluxSpace d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφi : Integrable φ volume) (hφm : MemLp φ 2 volume)
    (hgi : Integrable (fun x => ‖gradient φ x‖) volume) (i : Fin d) :
    Integrable (fun x => u x * gradient φ x i) volume ∧
    Integrable (fun x => g x i * φ x) volume ∧
    (∫ x, u x * gradient φ x i) = -(∫ x, g x i * φ x) := by
  let A : FluxSpace d → ℝ := fun x => u x * gradient φ x i
  let C : FluxSpace d → ℝ := fun x => u x * φ x
  let D : FluxSpace d → ℝ := fun x => g x i * φ x
  have hgcont : Continuous (gradient φ) :=
    BMCompactCapacityV2.continuous_gradient_of_contDiff hφ
  have hcoord : Continuous (fun x => gradient φ x i) :=
    (PiLp.continuous_apply 2 _ i).comp hgcont
  have hAi : Integrable A volume := by
    apply (hgi.const_mul B).mono' (hum.aestronglyMeasurable.mul hcoord.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖u x * gradient φ x i‖ ≤ B * ‖gradient φ x‖
      rw [norm_mul]
      exact mul_le_mul (hB x) (PiLp.norm_apply_le _ _) (norm_nonneg _) hB0
  have hCi : Integrable C volume := by
    apply (hφi.mul_bdd hum.aestronglyMeasurable (ae_of_all _ hB)).congr
    exact ae_of_all _ fun x => mul_comm (φ x) (u x)
  have hDi : Integrable D volume :=
    memLp_one_iff_integrable.mp ((memLp_coordinate hg i).mul hφm)
  obtain ⟨L, hL, hLb⟩ := exists_dirichletCutoff_gradient_bound d
  have hgradBound (n : ℕ) (x : FluxSpace d) :
      ‖gradient (dirichletCutoff d ((n : ℝ) + 1)) x i‖ ≤ L := by
    apply (PiLp.norm_apply_le _ _).trans
    apply (hLb _ (by positivity) x).trans
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by nlinarith)
  have hEq (n : ℕ) :
      (∫ x, A x * dirichletCutoff d ((n : ℝ) + 1) x) +
        (∫ x, C x * gradient (dirichletCutoff d ((n : ℝ) + 1)) x i) =
          -(∫ x, D x * dirichletCutoff d ((n : ℝ) + 1) x) := by
    let η := dirichletCutoff d ((n : ℝ) + 1)
    have hη : ContDiff ℝ (⊤ : ℕ∞) η := dirichletCutoff_contDiff d _
    have hηc : HasCompactSupport η :=
      dirichletCutoff_hasCompactSupport d (R := (n : ℝ) + 1) (by positivity)
    have htest : SmoothTest univ (fun x => η x * φ x) :=
      ⟨hη.mul hφ, hηc.mul_right, subset_univ _⟩
    have he := (hw (fun x => η x * φ x) htest i).2.2
    simp only [Measure.restrict_univ] at he
    have hfirst : Integrable (fun x => A x * η x) :=
      hAi.mul_bdd hη.continuous.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (dirichletCutoff_bounds d _ x).1]
        exact (dirichletCutoff_bounds d _ x).2)
    have hsecond : Integrable (fun x => C x * gradient η x i) :=
      hCi.mul_bdd (((PiLp.continuous_apply 2 _ i).comp
        (BMCompactCapacityV2.continuous_gradient_of_contDiff hη)).aestronglyMeasurable)
        (ae_of_all _ (hgradBound n))
    calc
      _ = ∫ x, A x * η x + C x * gradient η x i := (integral_add hfirst hsecond).symm
      _ = ∫ x, u x * gradient (fun y => η y * φ y) x i := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change A x * η x + C x * gradient η x i =
            u x * gradient (fun y => η y * φ y) x i
          rw [gradient_fun_mul_actual (hη.differentiable (by simp) x)
            (hφ.differentiable (by simp) x)]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          dsimp [A, C]
          ring
      _ = -(∫ x, g x i * (η x * φ x)) := he
      _ = _ := by
        congr 1
        apply integral_congr_ae
        exact ae_of_all _ fun x => by dsimp [D, η]; ring
  have hlim := (tendsto_integral_mul_dirichletCutoff hAi).add
    (tendsto_integral_mul_gradient_dirichletCutoff hCi i)
  have hlim' := hlim.congr' (Eventually.of_forall hEq)
  have heq := tendsto_nhds_unique hlim' (tendsto_integral_mul_dirichletCutoff hDi).neg
  refine ⟨hAi, hDi, ?_⟩
  simpa only [add_zero] using heq


end HarmonicMeasure.Potential

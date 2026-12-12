module

public import DirichletCutoff

@[expose] public section


/-! Actual expanding cutoffs converge in integrable pairings. Their coordinate
gradient error tends to zero against every actual L1 function. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential

theorem eventually_dirichletCutoff_one (d : ℕ) (x : FluxSpace d) :
    ∀ᶠ n : ℕ in atTop, dirichletCutoff d ((n : ℝ) + 1) x = 1 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖)] with n hn
  exact dirichletCutoff_eq_one d (by positivity) hn

theorem eventually_gradient_dirichletCutoff_zero (d : ℕ) (x : FluxSpace d) :
    ∀ᶠ n : ℕ in atTop, gradient (dirichletCutoff d ((n : ℝ) + 1)) x = 0 := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ‖x‖)] with n hn
  exact gradient_dirichletCutoff_eq_zero_inner d (by positivity) hn

theorem tendsto_integral_mul_dirichletCutoff {d : ℕ} {ν : Measure (FluxSpace d)}
    {f : FluxSpace d → ℝ} (hf : Integrable f ν) :
    Tendsto (fun n : ℕ => ∫ x, f x * dirichletCutoff d ((n : ℝ) + 1) x ∂ν)
      atTop (𝓝 (∫ x, f x ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
  · exact Eventually.of_forall fun n => hf.aestronglyMeasurable.mul
      (dirichletCutoff_contDiff d ((n : ℝ) + 1)).continuous.aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
      simp only [norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (dirichletCutoff_bounds d ((n : ℝ) + 1) x).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (dirichletCutoff_bounds d _ x).2
  · exact hf.norm
  · exact ae_of_all _ fun x => tendsto_const_nhds.congr'
      ((eventually_dirichletCutoff_one d x).mono fun n hn => by
        change f x = f x * dirichletCutoff d ((n : ℝ) + 1) x
        rw [hn, mul_one])

theorem tendsto_integral_mul_gradient_dirichletCutoff {d : ℕ} {ν : Measure (FluxSpace d)}
    {f : FluxSpace d → ℝ} (hf : Integrable f ν) (i : Fin d) :
    Tendsto (fun n : ℕ => ∫ x, f x * gradient (dirichletCutoff d ((n : ℝ) + 1)) x i ∂ν)
      atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := exists_dirichletCutoff_gradient_bound d
  have hgrad (n : ℕ) (x : FluxSpace d) :
      ‖gradient (dirichletCutoff d ((n : ℝ) + 1)) x i‖ ≤ B := by
    apply (PiLp.norm_apply_le _ _).trans
    apply (hb _ (by positivity) x).trans
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by nlinarith)
  have hlim : Tendsto
      (fun n : ℕ => ∫ x, f x * gradient (dirichletCutoff d ((n : ℝ) + 1)) x i ∂ν)
      atTop (𝓝 (∫ _x : FluxSpace d, (0 : ℝ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ * B)
    · apply Eventually.of_forall
      intro n
      have hc : Continuous (fun x : FluxSpace d => gradient (dirichletCutoff d ((n : ℝ) + 1)) x i) :=
        (PiLp.continuous_apply 2 _ i).comp
          (BMCompactCapacityV2.continuous_gradient_of_contDiff (dirichletCutoff_contDiff d _))
      exact hf.aestronglyMeasurable.mul hc.aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hgrad n x) (norm_nonneg _)
    · exact hf.norm.mul_const B
    · exact ae_of_all _ fun x => tendsto_const_nhds.congr'
        ((eventually_gradient_dirichletCutoff_zero d x).mono fun n hn => by
          change (0 : ℝ) = f x * gradient (dirichletCutoff d ((n : ℝ) + 1)) x i
          rw [hn, PiLp.zero_apply, mul_zero])
  simpa only [integral_zero] using hlim


end HarmonicMeasure.Potential

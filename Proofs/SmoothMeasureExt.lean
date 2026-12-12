module

public import DirichletCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section


/-! Smooth compact tests genuinely determine finite regular Euclidean measures.
Reuses Yury Kudryashov's Mathlib smooth approximation theorem (Apache 2.0)
and Mathlib's Riesz--Markov uniqueness theorem. A proved smooth compact
cutoff turns the global approximants into uniformly bounded compact tests. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff CompactlySupported

namespace HarmonicMeasure.Potential

theorem exists_compact_smooth_bounded_approximation (d : ℕ)
    (f : C_c(Euclidean d, ℝ)) :
    ∃ φ : ℕ → Euclidean d → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      (∀ x, Tendsto (fun n => φ n x) atTop (𝓝 (f x))) ∧
      ∃ C : ℝ, ∀ n x, ‖φ n x‖ ≤ C := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε0 (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε1 (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    apply (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hn
  have hfu : UniformContinuous (f : Euclidean d → ℝ) :=
    CompactlySupportedContinuousMapClass.uniformContinuous f
  choose g hg hgf using fun n => hfu.exists_contDiff_dist_le (hε0 n)
  obtain ⟨A, hA⟩ := f.hasCompactSupport.exists_bound_of_continuousOn
    (f := fun x : Euclidean d => ‖x‖) continuous_norm.continuousOn
  let R : ℝ := |A| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let η := dirichletCutoff d R
  have hηone (x : Euclidean d) (hx : x ∈ tsupport f) : η x = 1 := by
    apply dirichletCutoff_eq_one d hR
    have hb := hA x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    dsimp [R]
    linarith [le_abs_self A]
  obtain ⟨B, hB⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  let φ : ℕ → Euclidean d → ℝ := fun n x => η x * g n x
  refine ⟨φ, ?_, ?_, |B| + 2, ?_⟩
  · intro n
    exact ⟨(dirichletCutoff_contDiff d R).mul (hg n),
      (dirichletCutoff_hasCompactSupport d hR).mul_right⟩
  · intro x
    have hgn : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      apply squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by simpa only [dist_eq_norm] using (hgf n x).le) hεlim
    have hp := (tendsto_const_nhds (x := η x)).mul hgn
    by_cases h0 : f x = 0
    · simpa only [φ, h0, mul_zero] using hp
    · simpa only [φ, hηone x (subset_closure h0), one_mul] using hp
  · intro n x
    have hgn : ‖g n x‖ ≤ |B| + 2 := by
      calc
        ‖g n x‖ ≤ ‖g n x - f x‖ + ‖f x‖ := by
          simpa only [sub_add_cancel] using norm_add_le (g n x - f x) (f x)
        _ ≤ ε n + B := add_le_add (by simpa only [dist_eq_norm] using (hgf n x).le) (hB x)
        _ ≤ |B| + 2 := by linarith [hε1 n, le_abs_self B]
    have hη : ‖η x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (dirichletCutoff_bounds d R x).1]
      exact (dirichletCutoff_bounds d R x).2
    change ‖η x * g n x‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ 1 * (|B| + 2) := mul_le_mul hη hgn (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

theorem measure_eq_of_integral_smooth_compact_eq
    (d : ℕ) (μ ν : Measure (Euclidean d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular]
    (h : ∀ φ : Euclidean d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x, φ x ∂μ) = ∫ x, φ x ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  obtain ⟨φ, hφ, hlim, C, hC⟩ := exists_compact_smooth_bounded_approximation d f
  have hMu : Tendsto (fun n => ∫ x, φ n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hφ n).1.continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ (hC n)) (ae_of_all _ hlim)
  have hν : Tendsto (fun n => ∫ x, φ n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (hφ n).1.continuous.aestronglyMeasurable) (integrable_const C)
      (fun n => ae_of_all _ (hC n)) (ae_of_all _ hlim)
  have he : (fun n => ∫ x, φ n x ∂μ) = (fun n => ∫ x, φ n x ∂ν) :=
    funext (fun n => h (φ n) (hφ n).1 (hφ n).2)
  rw [he] at hMu
  exact tendsto_nhds_unique hMu hν


end HarmonicMeasure.Potential

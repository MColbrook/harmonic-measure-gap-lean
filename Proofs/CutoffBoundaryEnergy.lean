module

public import DirichletCutoff
public import NewtonianFarField

@[expose] public section


/-!
# Actual vanishing cutoff-boundary energy

The genuine expanding cutoffs and the actual Newtonian far-field estimate
give a uniform squared-gradient boundary error of order R^(2-d). The bound
is uniform over all continuous functions dominated in absolute value by the
actual potential, so it applies to positive heat regularizations once their
genuine domination has been proved.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff ENNReal

namespace HarmonicMeasure.Potential

theorem volume_ball_zero_toReal_scale (d : ℕ) {R : ℝ} (hR : 0 < R) :
    (volume (ball (0 : Euclidean d) R)).toReal =
      R ^ d * (volume (ball (0 : Euclidean d) 1)).toReal := by
  have hpre := PDE.Internal.preimage_ball_toHilbert (0 : PDE.Vec d) hR
  have hvol : volume (PDE.euclideanBall (0 : PDE.Vec d) R) =
      volume (ball (0 : Euclidean d) R) := by
    rw [← hpre]
    simpa only [map_zero] using
      PDE.Internal.measurePreserving_toHilbert.measure_preimage measurableSet_ball.nullMeasurableSet
  calc
    (volume (ball (0 : Euclidean d) R)).toReal =
        (volume (PDE.euclideanBall (0 : PDE.Vec d) R)).toReal := congrArg ENNReal.toReal hvol.symm
    _ = R ^ d * (volume (PDE.euclideanBall (0 : PDE.Vec d) 1)).toReal :=
      PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hR
    _ = R ^ d * (volume (ball (0 : Euclidean d) 1)).toReal :=
      congrArg (fun a : ℝ≥0∞ => R ^ d * a.toReal) PDE.volume_ball_hilbert_eq_euclideanBall.symm

theorem integrable_sq_cutoff_boundary (d : ℕ) {R : ℝ} (hR : 0 < R)
    {u : Euclidean d → ℝ} (hu : Continuous u) :
    Integrable (fun x => ‖u x • gradient (dirichletCutoff d R) x‖ ^ 2) := by
  have hg : Continuous (gradient (dirichletCutoff d R)) :=
    BMCompactCapacityV2.continuous_gradient_of_contDiff (dirichletCutoff_contDiff d R)
  have hcg : HasCompactSupport (gradient (dirichletCutoff d R)) :=
    BMCompactCapacityV2.gradient_hasCompactSupport (dirichletCutoff_hasCompactSupport d hR)
  have hfield : HasCompactSupport (fun x => u x • gradient (dirichletCutoff d R) x) :=
    hcg.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right u (gradient (dirichletCutoff d R)))
  have hc : HasCompactSupport (fun x => ‖u x • gradient (dirichletCutoff d R) x‖ ^ 2) :=
    hfield.comp_left (g := fun a : Euclidean d => ‖a‖ ^ 2) (by simp)
  exact ((hu.smul hg).norm.pow 2).integrable_of_hasCompactSupport hc

theorem cutoff_boundary_energy_le (d : ℕ) (hd : 3 ≤ d)
    {R C B : ℝ} (hR : 0 < R) (hC : 0 ≤ C) (_hB : 0 ≤ B)
    (hgrad : ∀ x : Euclidean d, ‖gradient (dirichletCutoff d R) x‖ ≤ B / R)
    {u : Euclidean d → ℝ} (hu : Continuous u)
    (hfar : ∀ x : Euclidean d, R ≤ ‖x‖ → ‖u x‖ ≤ C / ‖x‖ ^ (d - 2)) :
    (∫ x, ‖u x • gradient (dirichletCutoff d R) x‖ ^ 2) ≤
      ((C * B) ^ 2 * (2 : ℝ) ^ d * (volume (ball (0 : Euclidean d) 1)).toReal) /
        R ^ (d - 2) := by
  let D : ℝ := (C * B) ^ 2 / R ^ (2 * (d - 2) + 2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcoeff : ((C / R ^ (d - 2)) * (B / R)) ^ 2 = D := by
    have hp : R ^ (2 * (d - 2) + 2) = (R ^ (d - 2)) ^ 2 * R ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    dsimp [D]
    rw [hp]
    field_simp
  have hpoint (x : Euclidean d) : ‖u x • gradient (dirichletCutoff d R) x‖ ^ 2 ≤
      (ball (0 : Euclidean d) (2 * R)).indicator (fun _ => D) x := by
    by_cases hx : x ∈ ball (0 : Euclidean d) (2 * R)
    · rw [indicator_of_mem hx]
      by_cases hinner : ‖x‖ ≤ R
      · simpa only [gradient_dirichletCutoff_eq_zero_inner d hR hinner,
          smul_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hD
      · have hxR : R ≤ ‖x‖ := (lt_of_not_ge hinner).le
        have hpow : R ^ (d - 2) ≤ ‖x‖ ^ (d - 2) := pow_le_pow_left₀ hR.le hxR _
        have huR : ‖u x‖ ≤ C / R ^ (d - 2) := (hfar x hxR).trans
          (div_le_div_of_nonneg_left hC (pow_pos hR _) hpow)
        have hprod : ‖u x • gradient (dirichletCutoff d R) x‖ ≤
            (C / R ^ (d - 2)) * (B / R) := by
          rw [norm_smul]
          exact mul_le_mul huR (hgrad x) (norm_nonneg _) (div_nonneg hC (pow_nonneg hR.le _))
        exact (pow_le_pow_left₀ (norm_nonneg _) hprod 2).trans_eq hcoeff
    · have houter : 2 * R ≤ ‖x‖ := le_of_not_gt (by simpa only [mem_ball_zero_iff] using hx)
      simp only [gradient_dirichletCutoff_eq_zero_outer d hR houter, smul_zero,
        norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), indicator_of_notMem hx, le_refl]
  have hvolfin : volume (ball (0 : Euclidean d) (2 * R)) < (⊤ : ℝ≥0∞) :=
    (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : Euclidean d) (2 * R)).measure_lt_top
  let : IsFiniteMeasure (volume.restrict (ball (0 : Euclidean d) (2 * R))) :=
    isFiniteMeasure_restrict.mpr hvolfin.ne
  have hconst : IntegrableOn (fun _ : Euclidean d => D) (ball (0 : Euclidean d) (2 * R)) :=
    integrable_const D
  have hdom := MeasureTheory.IntegrableOn.integrable_indicator hconst measurableSet_ball
  have hI := integral_mono (integrable_sq_cutoff_boundary d hR hu) hdom hpoint
  have he : (∫ x, (ball (0 : Euclidean d) (2 * R)).indicator (fun _ => D) x) =
      D * (volume (ball (0 : Euclidean d) (2 * R))).toReal := by
    rw [integral_indicator measurableSet_ball, integral_const]
    simp only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
    ring
  rw [he, volume_ball_zero_toReal_scale d (by positivity)] at hI
  have hfinal : D * ((2 * R) ^ d * (volume (ball (0 : Euclidean d) 1)).toReal) =
      ((C * B) ^ 2 * (2 : ℝ) ^ d * (volume (ball (0 : Euclidean d) 1)).toReal) / R ^ (d - 2) := by
    have hp : 2 * (d - 2) + 2 = d + (d - 2) := by omega
    dsimp [D]
    rw [hp, pow_add, mul_pow]
    field_simp
    ring
  rwa [hfinal] at hI

/-- Actual source support and mass supply one common boundary-energy constant
for every continuous function dominated by the actual potential. -/
theorem exists_uniform_cutoff_boundary_bound_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ M D : ℝ, 0 < M ∧ 0 ≤ D ∧ ∀ R : ℝ, 2 * M ≤ R →
      ∀ u : Euclidean d → ℝ, Continuous u →
        (∀ x, ‖u x‖ ≤ (newtonianPotential d μ x).toReal) →
        (∫ x, ‖u x • gradient (dirichletCutoff d R) x‖ ^ 2) ≤ D / R ^ (d - 2) := by
  obtain ⟨M, hM, hfar⟩ :=
    exists_newtonianPotential_farField_bound_of_compact_source d hd μ K hK hμ
  obtain ⟨B, hB, hgrad⟩ := exists_dirichletCutoff_gradient_bound d
  let C : ℝ := (newtonianCoefficient d).toReal * (μ univ).toReal * (2 : ℝ) ^ (d - 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨M, (C * B) ^ 2 * (2 : ℝ) ^ d * (volume (ball (0 : Euclidean d) 1)).toReal,
    hM, by positivity, ?_⟩
  intro R hR u hu hdom
  have hRp : 0 < R := by linarith
  exact cutoff_boundary_energy_le d hd hRp hC hB.le (hgrad R hRp) hu
    (fun x hx => (hdom x).trans (hfar x (hR.trans hx)))

theorem tendsto_cutoff_boundary_energy_zero_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    (u : ℕ → Euclidean d → ℝ) (hu : ∀ n, Continuous (u n))
    (hdom : ∀ n x, ‖u n x‖ ≤ (newtonianPotential d μ x).toReal) :
    Tendsto (fun n : ℕ => ∫ x,
      ‖u n x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨M, D, hM, hD, hbound⟩ :=
    exists_uniform_cutoff_boundary_bound_of_compact_source d hd μ K hK hμ
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => D / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := D)).mul (tendsto_inv_atTop_zero.comp hn)
  have hlarge := hn.eventually (eventually_ge_atTop (2 * M))
  have hupper : ∀ᶠ n : ℕ in atTop,
      (∫ x, ‖u n x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x‖ ^ 2) ≤ D / ((n : ℝ) + 1) := by
    filter_upwards [hlarge] with n hnM
    have hbase : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (d - 2) := by
      simpa only [pow_one] using pow_le_pow_right₀ hbase (by omega : 1 ≤ d - 2)
    exact (hbound _ hnM (u n) (hu n) (hdom n)).trans
      (div_le_div_of_nonneg_left hD (by positivity) hpow)
  exact squeeze_zero' (Eventually.of_forall (fun n => integral_nonneg (fun _ => sq_nonneg _)))
    hupper hlim

end HarmonicMeasure.Potential


module

public import CutoffBoundaryEnergy
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section


/-!
# Actual vanishing cutoff flux against the L2 weak field

Mathlib's literal L2 inner product is the actual integral pairing. Its
Cauchy–Schwarz inequality and the genuine cutoff-boundary energy limit
therefore prove vanishing of the actual weak-gradient boundary flux.
No desired flux limit is supplied as a defining property of a potential.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ENNReal

namespace HarmonicMeasure.Potential

theorem integral_inner_eq_inner_toLp {d : ℕ} {g h : Euclidean d → Euclidean d}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    (∫ x, inner ℝ (g x) (h x)) = inner ℝ (hg.toLp g) (hh.toLp h) := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hg, MemLp.coeFn_toLp hh] with x hx hy
  rw [hx, hy]

theorem norm_sq_toLp_eq_integral {d : ℕ} {h : Euclidean d → Euclidean d}
    (hh : MemLp h 2 volume) : ‖hh.toLp h‖ ^ 2 = ∫ x, ‖h x‖ ^ 2 := by
  calc
    ‖hh.toLp h‖ ^ 2 = inner ℝ (hh.toLp h) (hh.toLp h) := (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, inner ℝ (h x) (h x) := (integral_inner_eq_inner_toLp hh hh).symm
    _ = ∫ x, ‖h x‖ ^ 2 := integral_congr_ae
      (Eventually.of_forall (fun x => real_inner_self_eq_norm_sq (h x)))

theorem tendsto_integral_inner_zero_of_energy_zero {d : ℕ}
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    {h : ℕ → Euclidean d → Euclidean d} (hh : ∀ n, MemLp (h n) 2 volume)
    (hlim : Tendsto (fun n => ∫ x, ‖h n x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, inner ℝ (g x) (h n x)) atTop (𝓝 0) := by
  let G := hg.toLp g
  let H := fun n => (hh n).toLp (h n)
  have hnorm : Tendsto (fun n => ‖H n‖) atTop (𝓝 0) := by
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    change Tendsto (fun n => Real.sqrt (∫ x, ‖h n x‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) at hsqrt
    have he (n : ℕ) : Real.sqrt (∫ x, ‖h n x‖ ^ 2) = ‖H n‖ := by
      rw [← norm_sq_toLp_eq_integral (hh n), Real.sqrt_sq_eq_abs, abs_norm]
    simpa only [he, Real.sqrt_zero] using hsqrt
  have hbound (n : ℕ) : ‖∫ x, inner ℝ (g x) (h n x)‖ ≤ ‖G‖ * ‖H n‖ := by
    rw [integral_inner_eq_inner_toLp hg (hh n)]
    exact norm_inner_le_norm _ _
  have hupper : Tendsto (fun n => ‖G‖ * ‖H n‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := ‖G‖)).mul hnorm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := hupper.eventually (gt_mem_nhds hε)
  filter_upwards [he] with n hn
  rw [dist_zero_right]
  exact (hbound n).trans_lt hn

/-- The source, potential domination, cutoffs and L2 weak field are actual
objects. The boundary flux tends to zero uniformly in the chosen dominated
continuous family, by the already proved quantitative boundary energy. -/
theorem tendsto_cutoff_boundary_flux_zero_of_compact_source
    (d : ℕ) (hd : 3 ≤ d) (μ : Measure (Euclidean d)) [IsFiniteMeasure μ]
    (K : Set (Euclidean d)) (hK : IsCompact K) (hμ : μ Kᶜ = 0)
    {g : Euclidean d → Euclidean d} (hg : MemLp g 2 volume)
    (u : ℕ → Euclidean d → ℝ) (hu : ∀ n, Continuous (u n))
    (hdom : ∀ n x, ‖u n x‖ ≤ (newtonianPotential d μ x).toReal) :
    Tendsto (fun n : ℕ => ∫ x,
      inner ℝ (g x) (u n x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x)) atTop (𝓝 0) := by
  have hh (n : ℕ) : MemLp
      (fun x => u n x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) 2 volume := by
    have hc : HasCompactSupport (gradient (dirichletCutoff d ((n : ℝ) + 1))) :=
      BMCompactCapacityV2.gradient_hasCompactSupport
        (dirichletCutoff_hasCompactSupport d (by positivity))
    have hfield : HasCompactSupport
        (fun x => u n x • gradient (dirichletCutoff d ((n : ℝ) + 1)) x) :=
      hc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_smul_subset_right (u n) _)
    exact ((hu n).smul (BMCompactCapacityV2.continuous_gradient_of_contDiff
      (dirichletCutoff_contDiff d _))).memLp_of_hasCompactSupport hfield
  exact tendsto_integral_inner_zero_of_energy_zero hg hh
    (tendsto_cutoff_boundary_energy_zero_of_compact_source d hd μ K hK hμ u hu hdom)

end HarmonicMeasure.Potential


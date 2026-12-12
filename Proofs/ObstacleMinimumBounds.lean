module

public import MinimumSequence

@[expose] public section

set_option backward.privateInPublic true


/-!
# Bounds for the actual thin-obstacle capacity minimum

Actual smooth obstacle approximants are clipped before taking a limit.
Their energies approach the true minimum. The proved midpoint-gap theorem
forces convergence in the actual homogeneous graph, and an actual Lq
almost-everywhere subsequence transfers the scalar bounds to the minimum.
The obstacle class remains the closure of pointwise smooth competitors.
-/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace HarmonicMeasure.Potential
open BMCompactPDE

private instance instDirichletExponentFact : Fact (1 ≤ ENNReal.ofReal (2 : ℝ)) := ⟨by norm_num⟩

variable {d : ℕ} (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

def smoothDirichletGraph (φ : FluxSpace d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    exteriorHomogeneousGraph 2 q d := by
  let hu := BMCompactCapacityV2.smooth_compactSupport_memLp (ENNReal.ofReal q) hφ hcφ
  let hg := BMCompactCapacityV2.gradient_smooth_compactSupport_memLp (ENNReal.ofReal (2 : ℝ)) hφ hcφ
  let z : ExteriorScalarLp q d × ExteriorVectorLp 2 d := (hu.toLp φ, hg.toLp (gradient φ))
  exact ⟨z, (exteriorSmoothGraph 2 q d).le_topologicalClosure
    ⟨φ, ⟨hφ, hcφ, subset_univ _⟩, MemLp.coeFn_toLp hu, MemLp.coeFn_toLp hg⟩⟩

theorem smoothDirichletGraph_scalar_ae (φ : FluxSpace d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ((smoothDirichletGraph q φ hφ hcφ).1.1 : FluxSpace d → ℝ) =ᵐ[volume] φ :=
  MemLp.coeFn_toLp (BMCompactCapacityV2.smooth_compactSupport_memLp (ENNReal.ofReal q) hφ hcφ)

theorem smoothDirichletGraph_gradient_ae (φ : FluxSpace d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ((smoothDirichletGraph q φ hφ hcφ).1.2 : FluxSpace d → FluxSpace d) =ᵐ[volume] gradient φ :=
  MemLp.coeFn_toLp (BMCompactCapacityV2.gradient_smooth_compactSupport_memLp
    (ENNReal.ofReal (2 : ℝ)) hφ hcφ)

theorem smoothDirichletGraph_mem_capacityClass {K : Set (FluxSpace d)}
    {φ : FluxSpace d → ℝ} (hφ : BMCompactCapacityV2.Admissible K univ φ) :
    smoothDirichletGraph q φ hφ.1 hφ.2.1 ∈ exteriorCapacityClass 2 q K := by
  apply subset_closure
  exact ⟨φ, hφ, smoothDirichletGraph_scalar_ae q φ hφ.1 hφ.2.1,
    smoothDirichletGraph_gradient_ae q φ hφ.1 hφ.2.1⟩

theorem smoothDirichletGraph_energy (φ : FluxSpace d → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    ‖(smoothDirichletGraph q φ hφ hcφ).1.2‖ ^ (2 : ℝ) = ∫ x, ‖gradient φ x‖ ^ 2 := by
  rw [BMCompactNonlinear.lp_norm_rpow_eq_integral (by norm_num : 0 < (2 : ℝ))]
  simpa only [Real.rpow_two, Function.comp_def] using integral_congr_ae
    ((smoothDirichletGraph_gradient_ae q φ hφ hcφ).fun_comp (fun a => ‖a‖ ^ (2 : ℝ)))

/-- Every genuine homogeneous capacity minimum in the actual subcritical
Dirichlet graph has scalar values in [0,1] almost everywhere. -/
theorem dirichletCapacity_minimum_ae_bounds
    (hd : 3 ≤ d) (hq : q = (d : ℝ) * 2 / ((d : ℝ) - 2))
    {K : Set (FluxSpace d)} {w : exteriorHomogeneousGraph 2 q d}
    (hw : w ∈ exteriorCapacityClass 2 q K)
    (hm : ∀ z ∈ exteriorCapacityClass 2 q K, ‖w.1.2‖ ^ (2 : ℝ) ≤ ‖z.1.2‖ ^ (2 : ℝ)) :
    ∀ᵐ x ∂volume, 0 ≤ (w.1.1 : FluxSpace d → ℝ) x ∧ (w.1.1 : FluxSpace d → ℝ) x ≤ 1 := by
  obtain ⟨v, hv, hvl⟩ := mem_closure_iff_seq_limit.mp hw
  choose φ hφ hvu hvg using hv
  have hε (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  choose ψ hψ hψb hψE using (fun n => exists_bounded_smooth_obstacle_competitor (hφ n) (hε n))
  let z : ℕ → exteriorHomogeneousGraph 2 q d := fun n =>
    smoothDirichletGraph q (ψ n) (hψ n).1 (hψ n).2.1
  have hz (n : ℕ) : z n ∈ exteriorCapacityClass 2 q K :=
    smoothDirichletGraph_mem_capacityClass q (hψ n)
  have hcontJ : Continuous (fun a : exteriorHomogeneousGraph 2 q d => ‖a.1.2‖ ^ (2 : ℝ)) :=
    (continuous_snd.comp continuous_subtype_val).norm.rpow_const (fun _ => Or.inr (by norm_num))
  have hJv : Tendsto (fun n => ‖(v n).1.2‖ ^ (2 : ℝ)) atTop (𝓝 (‖w.1.2‖ ^ (2 : ℝ))) :=
    (hcontJ.tendsto w).comp hvl
  have hEφ (n : ℕ) : (∫ x, ‖gradient (φ n) x‖ ^ 2) = ‖(v n).1.2‖ ^ (2 : ℝ) := by
    rw [BMCompactNonlinear.lp_norm_rpow_eq_integral (by norm_num : 0 < (2 : ℝ))]
    simpa only [Real.rpow_two, Function.comp_def] using
      (integral_congr_ae ((hvg n).fun_comp (fun a => ‖a‖ ^ (2 : ℝ)))).symm
  have hEbound (n : ℕ) : ‖(z n).1.2‖ ^ (2 : ℝ) ≤
      ‖(v n).1.2‖ ^ (2 : ℝ) + 1 / ((n : ℝ) + 1) := by
    calc
      ‖(z n).1.2‖ ^ (2 : ℝ) = ∫ x, ‖gradient (ψ n) x‖ ^ 2 :=
        smoothDirichletGraph_energy q (ψ n) (hψ n).1 (hψ n).2.1
      _ ≤ (∫ x, ‖gradient (φ n) x‖ ^ 2) + 1 / ((n : ℝ) + 1) := hψE n
      _ = ‖(v n).1.2‖ ^ (2 : ℝ) + 1 / ((n : ℝ) + 1) := by rw [hEφ n]
  have hJz : Tendsto (fun n => ‖(z n).1.2‖ ^ (2 : ℝ)) atTop (𝓝 (‖w.1.2‖ ^ (2 : ℝ))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hJv.add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n => hm (z n) (hz n)) hEbound
  have hzt : Tendsto z atTop (𝓝 w) :=
    dirichletCapacity_minimizingSequence_tendsto q hd hq hw hm hz hJz
  have hs : Tendsto (fun n : ℕ => (z n).1.1) atTop (𝓝 w.1.1) :=
    (continuous_fst.tendsto w.1).comp ((continuous_subtype_val.tendsto w).comp hzt)
  obtain ⟨σ, hσ, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hs).exists_seq_tendsto_ae
  have hbounds (n : ℕ) : ∀ᵐ x ∂volume,
      0 ≤ ((z n).1.1 : FluxSpace d → ℝ) x ∧
        ((z n).1.1 : FluxSpace d → ℝ) x ≤ 1 + 1 / ((n : ℝ) + 1) := by
    filter_upwards [smoothDirichletGraph_scalar_ae q (ψ n) (hψ n).1 (hψ n).2.1] with x hx
    change 0 ≤ (smoothDirichletGraph q (ψ n) (hψ n).1 (hψ n).2.1).1.1 x ∧ _
    rw [hx]
    exact hψb n x
  have hδσ : Tendsto (fun n : ℕ => 1 / (((σ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
  filter_upwards [ae_all_iff.2 hbounds, hAE] with x hx hl
  refine ⟨ge_of_tendsto hl (Eventually.of_forall (fun n => (hx (σ n)).1)), ?_⟩
  have hu := le_of_tendsto_of_tendsto hl
    ((tendsto_const_nhds (x := (1 : ℝ))).add hδσ)
    (Eventually.of_forall (fun n => (hx (σ n)).2))
  simpa only [add_zero] using hu

end HarmonicMeasure.Potential


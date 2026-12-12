module

public import BrownianHeatKernel
public import HeatTestEvolution
public import IntegratedGenerator

@[expose] public section


/-! Actual finite-dimensional Brownian generator on every smooth compact test.
The transition measure is already identified with K_(t/2). Actual kernel
evolution, compact Green integration by parts, Feller continuity and FTC
derive the integrated C0 identity. The actual generator is therefore 1/2
times the literal Euclidean Laplacian; no generator assertion is a premise. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ContDiff Laplacian ZeroAtInfty CompactlySupported NNReal

namespace HarmonicMeasure.Heat

def halfLaplacianC0 (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) : C₀(Ambient d, ℝ) := by
  have hH : HasCompactSupport (rawHessian (f : Ambient d → ℝ)) :=
    (BMCompactCapacityV2.gradient_hasCompactSupport hc).fderiv (𝕜 := ℝ)
  have hT : HasCompactSupport (hessianTrace (f : Ambient d → ℝ)) :=
    hH.comp_left (g := fun A : Ambient d →L[ℝ] Ambient d =>
      LinearMap.trace ℝ (Ambient d) A.toLinearMap) (by simp)
  refine ⟨⟨fun x => (1 / 2 : ℝ) * hessianTrace (f : Ambient d → ℝ) x,
    continuous_const.mul (smooth_hessianTrace_continuous d f hf)⟩, ?_⟩
  exact (show HasCompactSupport (fun x => (1 / 2 : ℝ) * hessianTrace (f : Ambient d → ℝ) x)
    from hT.mul_left).is_zero_at_infty

theorem halfLaplacianC0_apply (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) (x : Ambient d) :
    halfLaplacianC0 d f hf hc x = (1 / 2 : ℝ) * Δ (f : Ambient d → ℝ) x := by
  change (1 / 2 : ℝ) * hessianTrace (f : Ambient d → ℝ) x = _
  rw [smooth_hessianTrace_eq_laplacian d hf x]

theorem realHeat_const_mul (d : ℕ) (t c : ℝ) (F : Ambient d → ℝ) (x : Ambient d) :
    realHeat d t (fun y => c * F y) x = c * realHeat d t F x := by
  unfold realHeat
  simp_rw [mul_left_comm (kernel d t (x - _)) c]
  rw [integral_const_mul]

theorem brownianC0Semigroup_hasDerivAt_time (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) {s : ℝ} (hs : 0 < s) (x : Ambient d) :
    HasDerivAt (fun r : ℝ => brownianC0Semigroup d (Real.toNNReal r) f x)
      (brownianC0Semigroup d (Real.toNNReal s) (halfLaplacianC0 d f hf hc) x) s := by
  have hLinear : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) s := by
    simpa only [id_eq] using (hasDerivAt_id s).div_const 2
  have hHeat := realHeat_test_hasDerivAt_time d (t := s / 2) hf hc
    (div_pos hs (by norm_num : (0 : ℝ) < 2)) x
  have hD := hHeat.comp s hLinear
  have hG : brownianC0Semigroup d (Real.toNNReal s) (halfLaplacianC0 d f hf hc) x =
      (1 / 2 : ℝ) * realHeat d (s / 2) (hessianTrace (f : Ambient d → ℝ)) x := by
    rw [brownianC0Semigroup_apply_pos d (Real.toNNReal_pos.mpr hs), Real.coe_toNNReal s hs.le]
    change realHeat d (s / 2) (fun y => (1 / 2 : ℝ) * hessianTrace (f : Ambient d → ℝ) y) x = _
    exact realHeat_const_mul d (s / 2) (1 / 2) _ x
  have hval : realHeat d (s / 2) (hessianTrace (f : Ambient d → ℝ)) x * (1 / 2) =
      brownianC0Semigroup d (Real.toNNReal s) (halfLaplacianC0 d f hf hc) x := by
    rw [hG]
    ring
  have hD' : HasDerivAt (fun r : ℝ => realHeat d (r / 2) f x)
      (brownianC0Semigroup d (Real.toNNReal s) (halfLaplacianC0 d f hf hc) x) s := by
    simpa only [Function.comp_def] using hD.congr_deriv hval
  apply hD'.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hs] with r hr
  rw [brownianC0Semigroup_apply_pos d (Real.toNNReal_pos.mpr hr), Real.coe_toNNReal r hr.le]

theorem brownianC0Semigroup_integrated_evolution (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) (t : ℝ≥0) :
    brownianC0Semigroup d t f - f =
      (brownianC0Semigroup d).orbitIntegral (halfLaplacianC0 d f hf hc) (t : ℝ) := by
  let S := brownianC0Semigroup d
  let g := halfLaplacianC0 d f hf hc
  have hF (x : Ambient d) : Continuous (fun r : ℝ => S (Real.toNNReal r) f x) :=
    (MarkovProcess.c0EvalCLM x).continuous.comp (S.continuous_operator_toNNReal f)
  have hG (x : Ambient d) : Continuous (fun r : ℝ => S (Real.toNNReal r) g x) :=
    (MarkovProcess.c0EvalCLM x).continuous.comp (S.continuous_operator_toNNReal g)
  have hInt : IntervalIntegrable (fun r : ℝ => S (Real.toNNReal r) g) volume 0 (t : ℝ) :=
    (S.continuous_operator_toNNReal g).intervalIntegrable _ _
  ext x
  change S t f x - f x = S.orbitIntegral g (t : ℝ) x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    (hF x).continuousOn
    (fun r hr => brownianC0Semigroup_hasDerivAt_time d f hf hc hr.1 x)
    ((hG x).intervalIntegrable 0 (t : ℝ))
  calc
    _ = ∫ r in (0 : ℝ)..(t : ℝ), S (Real.toNNReal r) g x := by
      simpa only [Real.toNNReal_coe, Real.toNNReal_zero, S.zero_apply] using hFTC.symm
    _ = _ := (MarkovProcess.c0EvalCLM x).intervalIntegral_comp_comm hInt

theorem mem_generatorDomain_brownianC0Semigroup (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) :
    f ∈ (brownianC0Semigroup d).generatorDomain :=
  HarmonicMeasure.Markov.mem_generatorDomain_of_integrated_evolution
    (brownianC0Semigroup d) f (halfLaplacianC0 d f hf hc)
      (brownianC0Semigroup_integrated_evolution d f hf hc)

theorem brownianC0Semigroup_generator_eq (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) :
    (brownianC0Semigroup d).generator ⟨f, mem_generatorDomain_brownianC0Semigroup d f hf hc⟩ =
      halfLaplacianC0 d f hf hc :=
  HarmonicMeasure.Markov.generator_eq_of_integrated_evolution
    (brownianC0Semigroup d) f (halfLaplacianC0 d f hf hc)
      (brownianC0Semigroup_integrated_evolution d f hf hc) _

theorem brownianC0Semigroup_generator_apply (d : ℕ) (f : C₀(Ambient d, ℝ))
    (hf : ContDiff ℝ (⊤ : ℕ∞) (f : Ambient d → ℝ))
    (hc : HasCompactSupport (f : Ambient d → ℝ)) (x : Ambient d) :
    (brownianC0Semigroup d).generator ⟨f, mem_generatorDomain_brownianC0Semigroup d f hf hc⟩ x =
      (1 / 2 : ℝ) * Δ (f : Ambient d → ℝ) x := by
  rw [brownianC0Semigroup_generator_eq d f hf hc, halfLaplacianC0_apply d f hf hc x]


end HarmonicMeasure.Heat

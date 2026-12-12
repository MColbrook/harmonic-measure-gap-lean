module

public import NewtonianDistribution

@[expose] public section


/-!
# The actual scalar Newtonian point source

The conclusion is the literal second-derivative test identity
`∫ Φ * (-Δ test) = test 0` for every smooth compactly supported test.
It follows from smooth regularization, actual integration by parts,
dominated convergence and the attributed Green representation formula.
No point-source or equilibrium-potential identity is an assumption.
-/

noncomputable section

open MeasureTheory Filter Set PDE PDE.NewtonRepresentation
open scoped Topology

namespace HarmonicMeasure.Potential.Native

variable {d : ℕ}

theorem continuous_scalarRegularization_eps {z : Vec d} (hz : z ≠ 0) :
    Continuous (fun ε : ℝ => scalarRegularization d ε z) := by
  have hq : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z)
    (fun h => hz (vecNormSq_eq_zero h.symm))
  unfold scalarRegularization
  refine continuous_const.mul ?_
  refine Continuous.rpow_const (by fun_prop) fun ε => Or.inl ?_
  positivity

theorem tendsto_integral_scalarRegularization_mul (hd : 3 ≤ d)
    {h : Vec d → ℝ} (hh : Continuous h) (hc : HasCompactSupport h) :
    Tendsto (fun ε : ℝ => ∫ y, scalarRegularization d ε y * h y) (𝓝[>] 0)
      (𝓝 (∫ y, scalarFundamental d y * h y)) := by
  haveI : NeZero d := ⟨by omega⟩
  have hz : ∀ᵐ y : Vec d ∂volume, y ≠ 0 := by
    simpa only [mem_singleton_iff] using
      (countable_singleton (0 : Vec d)).ae_notMem volume
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |scalarFundamental d y * h y|) ?_ ?_
    (integrable_scalarFundamental_mul hd hh hc).abs ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hreg : Continuous (scalarRegularization d ε) := by
      convert (contDiff_one_regPotential (d := d) (ne_of_gt hε)).continuous.neg using 1
      funext y
      exact scalarRegularization_eq_neg_regPotential hd ε y
    exact (hreg.mul hh).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [hz] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (scalarRegularization_nonneg hd ε y),
      abs_of_nonneg (scalarFundamental_nonneg hd y)]
    exact mul_le_mul_of_nonneg_right (scalarRegularization_le hd ε hy) (abs_nonneg _)
  · filter_upwards [hz] with y hy
    have hlim := ((continuous_scalarRegularization_eps hy).tendsto 0).mul_const (h y)
    simpa only [scalarRegularization_zero_eq] using
      hlim.mono_left nhdsWithin_le_nhds

theorem regKernel_neg (ε : ℝ) (z : Vec d) : regKernel ε (-z) = -regKernel ε z := by
  have hq : vecNormSq (-z) = vecNormSq z := by
    simp [vecNormSq, vecDot, Pi.neg_apply]
  simp only [regKernel, regCoef, hq, smul_neg]

theorem tendsto_integral_regKernel_gradient (hd : 0 < d)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    Tendsto (fun ε : ℝ => ∫ y, vecDot (regKernel ε y) (classicalGradient g y))
      (𝓝[>] 0) (𝓝 (-g 0)) := by
  have hG : ∀ i, Continuous fun y => classicalGradient g y i := fun i =>
    (contDiff_euclideanCoordDeriv hg i).continuous
  have hGc : ∀ i, HasCompactSupport fun y => classicalGradient g y i := fun i =>
    hasCompactSupport_euclideanCoordDeriv hgc i
  have hlim := tendsto_integral_regKernel_dot hd hG hGc (0 : Vec d)
  rw [← green_representation hd hg hgc (0 : Vec d)] at hlim
  simpa only [zero_sub, regKernel_neg, vecDot_neg_left, integral_neg, neg_neg] using
    hlim.neg

theorem continuous_laplacian_test {g : Vec d → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) : Continuous (euclideanCoordLaplacian g) := by
  unfold euclideanCoordLaplacian
  exact continuous_finsetSum _ fun i _ => (contDiff_euclideanCoordSecondDeriv hg i i).continuous

theorem hasCompactSupport_laplacian_test {g : Vec d → ℝ}
    (hgc : HasCompactSupport g) : HasCompactSupport (euclideanCoordLaplacian g) := by
  unfold euclideanCoordLaplacian
  have hz : HasCompactSupport (fun _ : Vec d => (0 : ℝ)) :=
    HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)
  have hs (s : Finset (Fin d)) :
      HasCompactSupport (fun x => ∑ i ∈ s, euclideanCoordSecondDeriv i i g x) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using hz
    | @insert i s hi ih =>
      have heq : (fun x => ∑ j ∈ insert i s, euclideanCoordSecondDeriv j j g x) =
          euclideanCoordSecondDeriv i i g +
            (fun x => ∑ j ∈ s, euclideanCoordSecondDeriv j j g x) := by
        funext x
        exact Finset.sum_insert hi
      rw [heq]
      exact (hasCompactSupport_euclideanCoordSecondDeriv hgc i i).add ih
  exact hs Finset.univ

/-- The literal scalar distributional Laplacian identity, including its
sign: `Δ Φ = -δ₀`. The test function is not assumed to vanish at the pole. -/
theorem integral_scalarFundamental_mul_laplacian (hd : 3 ≤ d)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∫ y, scalarFundamental d y * euclideanCoordLaplacian g y = -g 0 := by
  have hscalar := tendsto_integral_scalarRegularization_mul hd
    (continuous_laplacian_test hg) (hasCompactSupport_laplacian_test hgc)
  have hvector := tendsto_integral_regKernel_gradient (by omega : 0 < d) hg hgc
  have heq :
      (fun ε : ℝ => ∫ y, scalarRegularization d ε y * euclideanCoordLaplacian g y)
        =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ∫ y, vecDot (regKernel ε y) (classicalGradient g y)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [scalarRegularization_eq_neg_regPotential hd, neg_mul, integral_neg,
      integral_regPotential_mul_laplacian (ne_of_gt hε) hg hgc, neg_neg]
  exact tendsto_nhds_unique hscalar (hvector.congr' heq.symm)

/-- The paper's normalized point-source identity, written entirely as an
ordinary Lebesgue integral against every compact smooth test. -/
theorem integral_scalarFundamental_neg_laplacian (hd : 3 ≤ d)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) :
    ∫ y, scalarFundamental d y * (-euclideanCoordLaplacian g y) = g 0 := by
  simp only [mul_neg, integral_neg,
    integral_scalarFundamental_mul_laplacian hd hg hgc, neg_neg]

end HarmonicMeasure.Potential.Native


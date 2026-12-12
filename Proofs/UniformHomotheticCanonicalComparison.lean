module

public import UniformHomotheticExteriorComparison
public import SharpNewtonianBounds

@[expose] public section


/-! Genuine coarse comparison of canonical equilibrium measures. The constant
is selected before every homothetic copy and every larger isolated compact
source. The proof averages actual Brownian landing laws over an ordinary
containing sphere. Zero-mass Borel targets are included. This is a coarse
comparison only; no quantitative error tending to zero is asserted here. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal Classical

namespace HarmonicMeasure.Heat

theorem exists_uniform_homothetic_canonical_comparison (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ Q : ℝ,1≤Q ∧ ∀ (c : Ambient d) (r : NNReal) (hr : r≠0),
      let L := (positiveHomothety d c r hr) '' K
      ∀ (E : Set (Ambient d)) (hE : IsCompact E) (hEcap : newtonianCapacityOn d E≠0),
        L⊆E → E∩ball c (2*(r : ℝ))⊆L →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆L →
        (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) A≤
          ENNReal.ofReal Q*(homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)) A*
            (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) L ∧
        (homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)) A*
            (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) L≤
          ENNReal.ofReal Q*(canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) A := by
  obtain ⟨Q,hQ,hExterior⟩ := exists_uniform_homothetic_exterior_comparison d hd K hK hHalf hcap
  refine ⟨Q,hQ,?_⟩
  intro c r hr
  dsimp only
  intro E hE hEcap hLE hLocal A hA hAL
  let L := (positiveHomothety d c r hr) '' K
  let π := homotheticEquilibriumProbability d hd K hK hcap c r hr
  have hL : IsCompact L := hK.image (positiveHomothety d c r hr).continuous
  obtain ⟨M,hM,hBound⟩ := exists_positive_radius_of_compact d E hE
  let R := M+‖c‖+(r : ℝ)+1
  have hR : 0<R := by dsimp [R];positivity
  have hrR : (r : ℝ)<R := by dsimp [R];linarith [norm_nonneg c]
  have hEball : E⊆ball c R := by
    intro y hy
    apply mem_ball.mpr
    calc
      dist y c=‖y-c‖ := dist_eq_norm _ _
      _ ≤ ‖y‖+‖c‖ := norm_sub_le _ _
      _ ≤ M+‖c‖ := by linarith [hBound y hy]
      _ < R := by dsimp [R];linarith [r.coe_nonneg]
  have hComp (x : Ambient d) (hx : x∈sphere c R) :=
    hExterior c r hr E hE hLE hLocal A hA hAL x
      (by intro h;have hh:=mem_closedBall.mp h;rw [mem_sphere.mp hx] at hh;linarith)
  constructor
  · apply canonicalEquilibriumProbability_comparison_of_capacitary_comparison d hd E hE hEcap A L
      (ENNReal.ofReal Q*(π : Measure (Ambient d)) A)
    exact canonicalCapacitaryMeasure_comparison_of_sphere_hits d hd E hE c hR hEball A L hA hL.isClosed.measurableSet
      (ENNReal.ofReal Q*(π : Measure (Ambient d)) A) (fun x hx=>(hComp x hx).1)
  · apply canonicalEquilibriumProbability_scaled_comparison_of_capacitary d hd E hE hEcap L A
      ((π : Measure (Ambient d)) A) (ENNReal.ofReal Q)
    exact canonicalCapacitaryMeasure_scaled_comparison_of_sphere_hits d hd E hE c hR hEball L A hL.isClosed.measurableSet hA
      ((π : Measure (Ambient d)) A) (ENNReal.ofReal Q) (measure_ne_top _ _)
      (fun x hx=>(hComp x hx).2)

end HarmonicMeasure.Heat

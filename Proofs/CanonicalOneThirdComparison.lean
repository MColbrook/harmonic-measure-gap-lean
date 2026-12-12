module

public import BrownianOneThirdExteriorComparison
public import BrownianScaledBoundaryComparison
public import SharpNewtonianBounds

@[expose] public section


/-! Actual two-sided canonical probability comparison for a compact half-ball
source isolated inside a distant sphere. The exact finite surrounding-sphere
law identifies the global capacitary measure; the canonical normalization and
zero-mass target cases are preserved. -/

set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open MeasureTheory Set Metric

theorem exists_uniform_one_third_canonical_comparison (d : ℕ) (hd : 3 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ L₀ : ℝ, 64 < L₀ ∧
      ∀ (L : ℝ), L₀ ≤ L →
      let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
      0 ≤ ε ∧ ε < 1 ∧
      ∀ (K : Set (Ambient d)) (hK : IsCompact K),
        K ⊆ closedBall (0 : Ambient d) (1 / 2) →
        ∀ (hcap : newtonianCapacityOn d K ≠ 0),
        ∀ (E : Set (Ambient d)) (hE : IsCompact E) (hEcap : newtonianCapacityOn d E ≠ 0),
        K ⊆ E → E ∩ ball (0 : Ambient d) (L ^ (2 / 3 : ℝ)) ⊆ K →
        ∀ (A : Set (Ambient d)), MeasurableSet A → A ⊆ K →
          ENNReal.ofReal (1 - ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A *
            (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) K ≤
              (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) A ∧
          (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) A ≤
            ENNReal.ofReal (1 + ε) * (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A *
              (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) K := by
  obtain ⟨C, hC, L₀, hL₀, hExterior⟩ := exists_uniform_one_third_exterior_comparison d hd
  refine ⟨C, hC, L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨hε0, hε1, hExt⟩ := hExterior L hL
  refine ⟨hε0, hε1, ?_⟩
  intro K hK hHalf hcap E hE hEcap hKE hLocal A hA hAK
  let ε := C * (L ^ (-1 / 3 : ℝ) + L ^ (-((d - 2 : ℕ) : ℝ) / 3))
  let π := canonicalEquilibriumProbability d hd K hK hcap
  obtain ⟨M, hM, hBound⟩ := exists_positive_radius_of_compact d E hE
  let T := M + L ^ (1 / 3 : ℝ) + 1
  have hR : 4 < L ^ (1 / 3 : ℝ) := (prefix_radii_large (hL₀.trans_le hL)).1
  have hT : 0 < T := by dsimp [T]; linarith
  have hRT : L ^ (1 / 3 : ℝ) < T := by dsimp [T]; linarith
  have hEball : E ⊆ ball (0 : Ambient d) T := by
    intro y hy
    apply mem_ball_zero_iff.mpr
    dsimp [T]
    linarith [hBound y hy]
  have hPoint (x : Ambient d) (hx : x ∈ sphere (0 : Ambient d) T) :=
    hExt K hK hHalf hcap E hE hKE hLocal A hA hAK x (by
      intro h
      have hh := mem_closedBall_zero_iff.mp h
      rw [mem_sphere_zero_iff_norm.mp hx] at hh
      linarith)
  constructor
  · have hh := canonicalCapacitaryMeasure_scaled_comparison_of_sphere_hits d hd E hE 0 hT hEball
      K A hK.isClosed.measurableSet hA
      (ENNReal.ofReal (1 - ε) * (π : Measure (Ambient d)) A) 1
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (fun x hx => by simpa only [one_mul] using (hPoint x hx).1)
    have hp := canonicalEquilibriumProbability_scaled_comparison_of_capacitary d hd E hE hEcap
      K A (ENNReal.ofReal (1 - ε) * (π : Measure (Ambient d)) A) 1 hh
    simpa only [one_mul] using hp
  · apply canonicalEquilibriumProbability_comparison_of_capacitary_comparison d hd E hE hEcap A K
      (ENNReal.ofReal (1 + ε) * (π : Measure (Ambient d)) A)
    exact canonicalCapacitaryMeasure_comparison_of_sphere_hits d hd E hE 0 hT hEball
      A K hA hK.isClosed.measurableSet (ENNReal.ofReal (1 + ε) * (π : Measure (Ambient d)) A)
      (fun x hx => (hPoint x hx).2)

end HarmonicMeasure.Heat

module

public import CanonicalSelfSimilarDimension
public import HarmonicMeasure.MeshCarrierTwo
public import PotentialDimension

@[expose] public section


/-! Actual exact dimension and the genuine d-2 lower bound for every nonpolar
normalized mesh/L attractor. The larger carrier is constructed and transported
back to the original maps/attractor; no exact-dimensionality premise is used. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

theorem meshAffineSystem_canonical_exact_dimension_lower
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (z : I → Euclidean d) (m : I → NNReal) (hm : ∀ i, m i ≠ 0)
    (hsmall : ∀ i, m i ≤ 1) (hz : ∀ i, ‖z i‖ ≤ (1/4 : ℝ))
    (hsep : ∀ i j, i ≠ j → max (m i : ℝ) (m j : ℝ) < dist (z i) (z j))
    (L : NNReal) (hL : (4 : NNReal) ≤ L)
    (hcap : newtonianCapacityOn d (meshAffineSystem z m hm hsmall hz hsep L hL).attractor ≠ 0) :
    ∃ s : NNReal,
      IsExactDimensional (canonicalEquilibriumProbability d hd
        (meshAffineSystem z m hm hsmall hz hsep L hL).attractor
        (meshAffineSystem z m hm hsmall hz hsep L hL).attractor_compact hcap :
        Measure (Euclidean d)) s ∧
      upperHausdorffDim (canonicalEquilibriumProbability d hd
        (meshAffineSystem z m hm hsmall hz hsep L hL).attractor
        (meshAffineSystem z m hm hsmall hz hsep L hL).attractor_compact hcap :
        Measure (Euclidean d)) = (s : ENNReal) ∧
      (d : ℝ) - 2 ≤ (s : ℝ) := by
  let S := meshSystemCarrierTwo z m hm hsmall hz hsep L hL
  have hHom : ∀ i y, S.maps i y = S.maps i 0 + (Dilation.ratio (S.maps i) : ℝ) • y := by
    intro i y
    simp only [S,meshSystemCarrierTwo_maps_formula,meshSystemCarrierTwo_ratio,smul_zero,add_zero]
  have hHalf : S.attractor ⊆ closedBall (0 : Euclidean d) (1/2) :=
    (meshSystemCarrierTwo_attractor_halfBall z m hm hsmall hz hsep L hL).trans ball_subset_closedBall
  have hcapS : newtonianCapacityOn d S.attractor ≠ 0 := by
    simpa only [S,meshSystemCarrierTwo_attractor] using hcap
  obtain ⟨s,hExact,hDim⟩ := HarmonicMeasure.Paper.exists_canonical_selfSimilar_exact_dimension d S hd
    hHom (meshSystemCarrierTwo_contains_ball_two z m hm hsmall hz hsep L hL) hHalf hcapS
  let μ : Measure (Euclidean d) := canonicalEquilibriumProbability d hd
    (meshAffineSystem z m hm hsmall hz hsep L hL).attractor
    (meshAffineSystem z m hm hsmall hz hsep L hL).attractor_compact hcap
  have hExact0 : IsExactDimensional μ s := by
    simpa only [μ,S,meshSystemCarrierTwo_attractor] using hExact
  have hDim0 : upperHausdorffDim μ = (s : ENNReal) := by
    simpa only [μ,S,meshSystemCarrierTwo_attractor] using hDim
  letI : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hμ : μ ≠ 0 := by
    intro heq
    have hu : μ univ = 1 := measure_univ
    have hfalse : (0 : ENNReal) = 1 := by simpa [heq] using hu
    exact zero_ne_one hfalse
  have hEnergy : newtonianEnergy d μ ≠ ∞ := by
    dsimp only [μ]
    rw [canonicalEquilibriumProbability_energy]
    exact ENNReal.inv_ne_top.mpr hcap
  have hLower := finiteNewtonianEnergy_dimension_lower_nat d hd μ hμ hEnergy
  rw [hDim0] at hLower
  change (((d-2 : ℕ) : NNReal) : ENNReal) ≤ (s : ENNReal) at hLower
  have hNN : ((d-2 : ℕ) : NNReal) ≤ s := ENNReal.coe_le_coe.mp hLower
  have hReal : ((d-2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hNN
  have hCast : ((d-2 : ℕ) : ℝ) = (d : ℝ)-2 := by
    rw [Nat.cast_sub (show 2 ≤ d by omega)]
    norm_num
  rw [hCast] at hReal
  exact ⟨s,hExact0,hDim0,hReal⟩

end HarmonicMeasure.Approximation

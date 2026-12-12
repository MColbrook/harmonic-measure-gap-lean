module

public import CanonicalCoarsePrefix
public import HarmonicMeasure.CoarsePrefixDimension
public import ExactDimensionExteriorConverse

@[expose] public section


/-! Actual equilibrium probabilities of the normalized separated homothety
systems are exact dimensional. The genuine coarse cylinder theorem discharges
the input of the attributed Cesaro/ergodic/SMB transport proof. The actual
symbolic minimizing law is constructed by the proved coding comap, not assumed.
The converse uses a genuine exterior Brownian connected-domain witness. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Paper
set_option maxHeartbeats 600000
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem exists_canonical_selfSimilar_exact_dimension (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃s : NNReal,IsExactDimensional
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) s ∧
      upperHausdorffDim
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))=
          (s : ℝ≥0∞) := by
  obtain ⟨Q,hQ,hpc⟩ := Heat.exists_canonical_coarse_spatial_prefix_comparison d hd S hHom hB hHalf hcap
  have hQpos : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  exact S.exists_spatial_exact_dimension_of_coarse_prefix_comparison _
    (canonicalEquilibriumProbability_carried d hd _ _ _) (inv_pos.mpr hQpos) hQpos hpc

theorem canonical_selfSimilar_upperHausdorffDim_le_sup (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    (upperHausdorffDim
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))).toReal≤
        Analytic.dimensionSup d := by
  obtain ⟨s,hExact,_hDim⟩ := exists_canonical_selfSimilar_exact_dimension d S hd hHom hB hHalf hcap
  exact Analytic.exact_equilibrium_upperHausdorffDim_le_sup d hd _ _ hcap s hExact

theorem exists_canonical_symbolic_minimizer (hd : 3≤d)
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃ν : Measure (ℕ→I),IsProbabilityMeasure ν ∧
      S.codedMeasure ν=
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) ∧
      newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹ := by
  let μ : Measure (Euclidean d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  have hfull : μ S.attractorᶜ=0 := canonicalEquilibriumProbability_carried d hd _ _ _
  have hCode : S.codedMeasure (S.symbolicMeasure μ)=μ := S.codedMeasure_symbolicMeasure μ hfull
  refine ⟨S.symbolicMeasure μ,S.symbolicMeasure_isProbability μ hfull,hCode,?_⟩
  rw [hCode]
  exact canonicalEquilibriumProbability_energy d hd _ _ _

theorem exists_canonical_selfSimilar_coded_exact_dimension (hd : 3≤d)
    (hHom : ∀i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ)•y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃(ν : Measure (ℕ→I)) (s : NNReal),IsProbabilityMeasure ν ∧
      S.codedMeasure ν=
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) ∧
      newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹ ∧
      IsExactDimensional (S.codedMeasure ν) s ∧ upperHausdorffDim (S.codedMeasure ν)=(s : ℝ≥0∞) ∧
      (s : ℝ)≤Analytic.dimensionSup d := by
  obtain ⟨ν,hProb,hCode,hE⟩ := exists_canonical_symbolic_minimizer d S hd hcap
  obtain ⟨s,hExact,hDim⟩ := exists_canonical_selfSimilar_exact_dimension d S hd hHom hB hHalf hcap
  have hs := Analytic.exact_equilibrium_dimension_le_sup d hd _ _ hcap s hExact
  refine ⟨ν,s,hProb,hCode,hE,?_,?_,hs⟩
  · rwa [hCode]
  · rwa [hCode]

end HarmonicMeasure.Paper

module

public import CanonicalChildMass

@[expose] public section


/-! Genuine positivity of every prefix and actual normalized coarse quotient
bounds. Positivity is derived by induction from the proved product estimate
and probability mass one on the attractor. The quotient constants are coarse;
no quantitative near-one error or Kelvin estimate is asserted. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

theorem canonicalProbability_all_prefixes_pos (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Ambient d) 1) (closedBall 0 1))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∀ w : List I,0<(canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d)).real
      (S.attractorCylinder w) := by
  let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  change ∀ w : List I,0<μ.real (S.attractorCylinder w)
  have hfull : μ S.attractorᶜ=0 := canonicalEquilibriumProbability_carried d hd _ _ _
  have hμK : μ S.attractor=1 := by
    calc
      _ = μ univ := by
        apply measure_congr
        filter_upwards [show ∀ᵐ x ∂μ,x∈S.attractor from ae_iff.mpr hfull] with x hx
        change (x∈S.attractor)=True
        exact propext (iff_true_intro hx)
      _ = 1 := measure_univ
  have hMass : μ.real S.attractor=1 := by
    change (μ S.attractor).toReal=1
    rw [hμK]
    rfl
  obtain ⟨p,hp,_hp1,hchild⟩ := canonical_uniform_child_mass_lower_bound d hd S hHom hB hHalf hInto hcap
  intro w
  induction w with
  | nil =>
    have he : S.attractorCylinder ([] : List I)=S.attractor := by
      simp [SimilaritySystem.attractorCylinder,SimilaritySystem.wordMap]
    rw [he,hMass]
    norm_num
  | cons i w ih => exact (mul_pos hp ih).trans_le (hchild i w)

theorem exists_canonical_coarse_prefix_ratio_comparison (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Ambient d) 1) (closedBall 0 1))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃ Q : ℝ,1≤Q ∧ S.SpatialPrefixRatioComparison
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d)) Q⁻¹ Q := by
  obtain ⟨Q,hQ,hpc⟩ := exists_canonical_coarse_spatial_prefix_comparison d hd S hHom hB hHalf hcap
  refine ⟨Q,hQ,?_⟩
  exact SimilaritySystem.SpatialPrefixComparison.to_ratio S hpc (inv_nonneg.mpr (zero_le_one.trans hQ))
    (zero_le_one.trans hQ) (canonicalProbability_all_prefixes_pos d hd S hHom hB hHalf hInto hcap)

end HarmonicMeasure.Heat

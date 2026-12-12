module

public import UniformHomotheticImageComparison
public import SelfSimilarHomotheticIsolation
public import HarmonicMeasure.SpatialPrefixComparison

@[expose] public section


/-! Actual coarse prefix comparison for the literal canonical equilibrium law.
Every word image and every Borel part of the actual attractor is included.
The geometric isolation is derived from the genuine carrier and homotheties.
No invariant law, positive cylinder mass or prefix comparison is assumed.
This does not assert the sharper source error tending to zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

omit [MeasurableSpace I] [BorelSpace I] in
theorem exists_canonical_coarse_spatial_prefix_comparison (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∃ Q : ℝ,1≤Q ∧ S.SpatialPrefixComparison
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d)) Q⁻¹ Q := by
  obtain ⟨Q,hQ,hComp⟩ := exists_uniform_homothetic_image_comparison d hd S.attractor S.attractor_compact hHalf hcap
  let μ : Measure (Ambient d) := canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap
  have hWord (w : List I) (A : Set (Ambient d)) (hA : MeasurableSet A) (hAK : A⊆S.attractor) :
      μ (S.wordMap w '' A)≤ENNReal.ofReal Q*μ A*μ (S.attractorCylinder w) ∧
      μ A*μ (S.attractorCylinder w)≤ENNReal.ofReal Q*μ (S.wordMap w '' A) := by
    have hr := selfSimilar_wordRatio_ne_zero d S w
    let e := positiveHomothety d (S.wordMap w 0) (S.wordRatio w) hr
    have heK : e '' S.attractor=S.attractorCylinder w :=
      (selfSimilar_attractorCylinder_eq_homothetic_image d S hHom w hr).symm
    have heA : e '' A=S.wordMap w '' A := by
      dsimp only [e]
      rw [←selfSimilar_wordMap_eq_positiveHomothety d S hHom w hr]
    have hLE : e '' S.attractor⊆S.attractor := by
      rw [heK,←S.attractor_inter_cylinderSet]
      exact inter_subset_left
    have hLocal := selfSimilar_attractor_local_homothetic_isolation d S hHom hB w hr
    have hh := hComp (S.wordMap w 0) (S.wordRatio w) hr S.attractor S.attractor_compact hcap
      hLE hLocal A hA hAK
    change μ (e '' A)≤ENNReal.ofReal Q*μ A*μ (e '' S.attractor) ∧
      μ A*μ (e '' S.attractor)≤ENNReal.ofReal Q*μ (e '' A) at hh
    rw [heA,heK] at hh
    exact hh
  have hQpos : 0<Q := lt_of_lt_of_le zero_lt_one hQ
  have hQinv : ENNReal.ofReal Q⁻¹*ENNReal.ofReal Q=1 := by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hQpos.le),inv_mul_cancel₀ (ne_of_gt hQpos)]
    norm_num
  refine ⟨Q,hQ,?_⟩
  constructor
  · intro w A hA hAK
    calc
      ENNReal.ofReal Q⁻¹*μ (S.attractorCylinder w)*μ A=
          ENNReal.ofReal Q⁻¹*(μ A*μ (S.attractorCylinder w)) := by ring
      _ ≤ ENNReal.ofReal Q⁻¹*(ENNReal.ofReal Q*μ (S.wordMap w '' A)) :=
        mul_le_mul' le_rfl (hWord w A hA hAK).2
      _ = μ (S.wordMap w '' A) := by rw [←mul_assoc,hQinv,one_mul]
  · intro w A hA hAK
    calc
      μ (S.wordMap w '' A)≤ENNReal.ofReal Q*μ A*μ (S.attractorCylinder w) := (hWord w A hA hAK).1
      _ = ENNReal.ofReal Q*μ (S.attractorCylinder w)*μ A := by ring

end HarmonicMeasure.Heat

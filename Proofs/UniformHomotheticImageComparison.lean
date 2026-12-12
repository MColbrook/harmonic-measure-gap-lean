module

public import UniformHomotheticCanonicalComparison

@[expose] public section


/-! Actual image-set form of the coarse canonical-measure comparison.
The normalized equilibrium probability of the local copy is transported by
the genuine homothety. This identifies every Borel part, including parts
of zero source probability. -/
noncomputable section
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat

theorem exists_uniform_homothetic_image_comparison (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (hHalf : K⊆closedBall (0 : Ambient d) (1/2)) (hcap : newtonianCapacityOn d K≠0) :
    ∃ Q : ℝ,1≤Q ∧ ∀ (c : Ambient d) (r : NNReal) (hr : r≠0),
      let e := positiveHomothety d c r hr
      ∀ (E : Set (Ambient d)) (hE : IsCompact E) (hEcap : newtonianCapacityOn d E≠0),
        e '' K⊆E → E∩ball c (2*(r : ℝ))⊆e '' K →
      ∀ (A : Set (Ambient d)), MeasurableSet A → A⊆K →
        (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' A)≤
          ENNReal.ofReal Q*(canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A*
            (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' K) ∧
        (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A*
            (canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' K)≤
          ENNReal.ofReal Q*(canonicalEquilibriumProbability d hd E hE hEcap : Measure (Ambient d)) (e '' A) := by
  obtain ⟨Q,hQ,hComp⟩ := exists_uniform_homothetic_canonical_comparison d hd K hK hHalf hcap
  refine ⟨Q,hQ,?_⟩
  intro c r hr
  dsimp only
  intro E hE hEcap hLE hLocal A hA hAK
  let e := positiveHomothety d c r hr
  have hImage : MeasurableSet (e '' A) := e.measurableEmbedding.measurableSet_image.mpr hA
  have hSub : e '' A⊆e '' K := image_mono hAK
  have hProb : (homotheticEquilibriumProbability d hd K hK hcap c r hr : Measure (Ambient d)) (e '' A)=
      (canonicalEquilibriumProbability d hd K hK hcap : Measure (Ambient d)) A := by
    rw [homotheticEquilibriumProbability,ProbabilityMeasure.toMeasure_map,
      Measure.map_apply e.continuous.measurable hImage,preimage_image_eq _ e.injective]
  have hh := hComp c r hr E hE hEcap hLE hLocal (e '' A) hImage hSub
  simpa only [hProb] using hh

end HarmonicMeasure.Heat

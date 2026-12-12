module

public import BrownianHomotheticFamilyPositivity
public import SelfSimilarFirstBallGeometry

@[expose] public section


/-! Actual first-generation positivity for the manuscript's normalized system.
The true finite separated-ball exterior and the actual Brownian landing laws
prove positivity; it is not supplied as a prefix assumption. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]

omit [MeasurableSpace I] [BorelSpace I] in
theorem canonicalProbability_first_cylinder_pos (d : ℕ) [NeZero d] (hd : 3≤d)
    (S : SimilaritySystem I (Ambient d))
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Ambient d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Ambient d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Ambient d) 1) (closedBall 0 1))
    (hcap : newtonianCapacityOn d S.attractor≠0) :
    ∀ i,0<(canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Ambient d)).real
      (S.attractorCylinder [i]) := by
  let r : I→NNReal := fun i=>Dilation.ratio (S.maps i)
  let c : I→Ambient d := fun i=>S.maps i 0
  have hr (i : I) : r i≠0 := Dilation.ratio_ne_zero (S.maps i)
  have he (i : I) : (positiveHomothety d (c i) (r i) (hr i) : Ambient d→Ambient d)=S.maps i := by
    funext y
    exact (hHom i y).symm
  have hInside (i : I) : closedBall (c i) (r i : ℝ)⊆closedBall (0 : Ambient d) 1 := by
    rw [←selfSimilar_map_closedBall_one d S hHom i]
    rintro x ⟨y,hy,rfl⟩
    exact hInto i hy
  have hLE (i : I) : (positiveHomothety d (c i) (r i) (hr i)) '' S.attractor⊆S.attractor := by
    rw [he i]
    rintro x ⟨y,hy,rfl⟩
    rw [S.attractor_invariant]
    exact mem_iUnion.mpr ⟨i,y,hy,rfl⟩
  have hLocal (i : I) : S.attractor∩ball (c i) (2*(r i : ℝ))⊆
      (positiveHomothety d (c i) (r i) (hr i)) '' S.attractor := by
    simpa [SimilaritySystem.wordMap,SimilaritySystem.wordRatio,c,r] using
      selfSimilar_attractor_local_homothetic_isolation d S hHom hB [i]
        (selfSimilar_wordRatio_ne_zero d S [i])
  have hh := canonicalProbability_positive_on_homothetic_family d hd S.attractor S.attractor_compact hHalf hcap
    S.attractor S.attractor_compact hcap c r hr
    (selfSimilar_child_closedBalls_disjoint d S hHom hB) hInside
    (selfSimilar_attractor_childBall_cover d S hHom hHalf) hLE hLocal
  intro i
  have hi := hh i
  rw [he i] at hi
  simpa [SimilaritySystem.attractorCylinder,SimilaritySystem.wordMap] using hi

end HarmonicMeasure.Heat

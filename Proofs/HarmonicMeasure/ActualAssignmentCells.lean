module

public import HarmonicMeasure.ApproximationCentres
public import HarmonicMeasure.FiniteNearestAssignment
public import HarmonicMeasure.CoarseAssignedMass

@[expose] public section


/-! Literal classwise nearest-centre assignment for all actual fine/coarse
sites. Fine points are assigned inside their retained least-U class; coarse
points are assigned inside the actual coarse domain. The cells are Borel,
disjoint, exhaust that domain and stay in their individual mesh balls. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
variable (E F Fn : Set X) (J : ℕ) (U V : Fin J → Set X) (h : Fin J → NNReal)
  (δ : ℝ) (k : NNReal)
variable [∀ i : Fin J,Fintype {x : X // x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val}]
  [Fintype (CoarseSiteIndex E F δ k)]

def actualAssignmentCell : ApproximationIndex E F J V h δ k → Set X
  | .inl i => finiteNearestCell (leastCoverClass J Fn U i.1)
      (fun x : {x : X // x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.1.val} => (x : X)) i.2
  | .inr z => finiteNearestCell (coarseAvailable E F δ)
      (fun x : CoarseSiteIndex E F δ k => (x : X)) z

 theorem measurableSet_actualAssignmentCell (hE : MeasurableSet E) (hFn : MeasurableSet Fn)
    (hU : ∀ i,MeasurableSet (U i)) :
    ∀ a : ApproximationIndex E F J V h δ k,MeasurableSet (actualAssignmentCell E F Fn J U V h δ k a) := by
  intro a
  rcases a with ⟨i,x⟩ | x
  · exact measurableSet_finiteNearestCell _ (measurableSet_leastCoverClass J Fn hFn U hU i) _ x
  · exact measurableSet_finiteNearestCell _ (measurableSet_coarseAvailable E F hE δ) _ x

 theorem actualAssignmentCell_disjoint (hFnF : Fn⊆F) (hδ : 0<δ) :
    Pairwise (Disjoint on (actualAssignmentCell E F Fn J U V h δ k)) := by
  intro a b hab
  rcases a with ⟨i,x⟩ | x
  · rcases b with ⟨j,y⟩ | y
    · by_cases hij : i=j
      · subst j
        exact finiteNearestCell_disjoint _ _ (fun he => hab (by cases he;rfl))
      · apply Set.disjoint_left.mpr
        intro z hz1 hz2
        exact Set.disjoint_left.mp (leastCoverClass_pairwise J Fn U hij) hz1.1 hz2.1
    · apply Set.disjoint_left.mpr
      intro z hz1 hz2
      exact Set.disjoint_left.mp (disjoint_F_coarseAvailable E F hδ) (hFnF hz1.1.1.1) hz2.1
  · rcases b with ⟨j,y⟩ | y
    · apply Set.disjoint_left.mpr
      intro z hz1 hz2
      exact Set.disjoint_left.mp (disjoint_F_coarseAvailable E F hδ) (hFnF hz2.1.1.1) hz1.1
    · exact finiteNearestCell_disjoint _ _ (fun he => hab (by cases he;rfl))

 theorem iUnion_actualAssignmentCell (hE : TotallyBounded E) (hk : k≠0)
    (hFncover : Fn⊆⋃ i,U i)
    (hfine : ∀ i : Fin J,∀ x,x∈leastCoverClass J Fn U i →
      ∃ z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,dist x z≤h i) :
    (⋃ a : ApproximationIndex E F J V h δ k,actualAssignmentCell E F Fn J U V h δ k a)=
      Fn∪coarseAvailable E F δ := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := mem_iUnion.mp hx
    rcases a with ⟨i,z⟩ | z
    · exact Or.inl ha.1.1.1
    · exact Or.inr ha.1
  · intro hx
    rcases hx with hx | hx
    · have hclasses := leastCoverClass_union J Fn U hFncover
      rw [←hclasses] at hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hc : ∀ y∈leastCoverClass J Fn U i,
          ∃ z : {z : X // z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val},
            dist y (z : X)≤h i := by
        intro y hy
        obtain ⟨z,hz,hyz⟩ := hfine i y hy
        exact ⟨⟨z,hz⟩,hyz⟩
      have heq := iUnion_finiteNearestCell (leastCoverClass J Fn U i)
        (fun z : {z : X // z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val} => (z : X)) (h i) hc
      have hxunion : x∈⋃ z : {z : X // z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val},
          finiteNearestCell (leastCoverClass J Fn U i)
            (fun z : {z : X // z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val} => (z : X)) z := by rw [heq];exact hi
      obtain ⟨z,hz⟩ := mem_iUnion.mp hxunion
      exact mem_iUnion.mpr ⟨.inl ⟨i,z⟩,hz⟩
    · have hc : ∀ y∈coarseAvailable E F δ,
          ∃ z : CoarseSiteIndex E F δ k,dist y (z : X)≤k := by
        intro y hy
        obtain ⟨z,hz,hyz⟩ := coarseSites_cover E F hE δ k hk y hy
        exact ⟨⟨z,hz⟩,hyz⟩
      have heq := iUnion_finiteNearestCell (coarseAvailable E F δ)
        (fun z : CoarseSiteIndex E F δ k => (z : X)) (k : ℝ) hc
      have hxunion : x∈⋃ z : CoarseSiteIndex E F δ k,
          finiteNearestCell (coarseAvailable E F δ) (fun z : CoarseSiteIndex E F δ k => (z : X)) z := by rw [heq];exact hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hxunion
      exact mem_iUnion.mpr ⟨.inr z,hz⟩

 theorem actualAssignmentCell_subset_meshBall (hE : TotallyBounded E) (hk : k≠0)
    (hfine : ∀ i : Fin J,∀ x,x∈leastCoverClass J Fn U i →
      ∃ z∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,dist x z≤h i) :
    ∀ a : ApproximationIndex E F J V h δ k,
      actualAssignmentCell E F Fn J U V h δ k a⊆
        Metric.closedBall (approximationCentre E F J V h δ k a)
          (approximationMesh E F J V h δ k a : ℝ) := by
  intro a
  rcases a with ⟨i,z⟩ | z
  · apply finiteNearestCell_subset_ball
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hfine i x hx
    exact ⟨⟨y,hy⟩,hxy⟩
  · apply finiteNearestCell_subset_ball
    intro x hx
    obtain ⟨y,hy,hxy⟩ := coarseSites_cover E F hE δ k hk x hx
    exact ⟨⟨y,hy⟩,hxy⟩

end HarmonicMeasure.Approximation

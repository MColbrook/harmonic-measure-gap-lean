module

public import HarmonicMeasure.SeparatedNets

@[expose] public section


/-! Actual staged maximal separated sets from the approximation's available
sets. Earlier open regions and the closed three-mesh neighbourhoods of earlier
centres are removed literally. The proof derives the resulting coverage and
cross-class separation; the capacity/buffer construction of those regions is
not assumed to have been proved here. -/
noncomputable section
open Set Function Metric
open scoped NNReal ENNReal
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

def fineSites (E : Set X) (V : ℕ → Set X) (h : ℕ → NNReal) (n : ℕ) : Set X :=
  Metric.maximalSeparatedSet (h n)
    ((E∩V n) \ (⋃ j : Fin n,V j ∪
      ⋃ z∈fineSites E V h j,Metric.closedBall z (3*(h j : ℝ))))
termination_by n

def fineAvailable (E : Set X) (V : ℕ → Set X) (h : ℕ → NNReal) (n : ℕ) : Set X :=
  (E∩V n) \ (⋃ j : Fin n,V j ∪
    ⋃ z∈fineSites E V h j,Metric.closedBall z (3*(h j : ℝ)))

 theorem fineSites_eq (E : Set X) V h n :
    fineSites E V h n=Metric.maximalSeparatedSet (h n) (fineAvailable E V h n) := by
  rw [fineSites]
  rfl

 theorem fineSites_subset_available (E : Set X) V h n :
    fineSites E V h n⊆fineAvailable E V h n := by
  rw [fineSites_eq]
  exact Metric.maximalSeparatedSet_subset

 theorem fineAvailable_subset (E : Set X) V h n : fineAvailable E V h n⊆E∩V n :=
  fun _ hx => hx.1

 theorem fineSites_finite (E : Set X) (hE : TotallyBounded E) V h
    (hh : ∀ n,h n≠0) (n : ℕ) : (fineSites E V h n).Finite := by
  have hsub : fineAvailable E V h n⊆E := fun _ hx => hx.1.1
  have hp := packingNumber_ne_top_of_totallyBounded (fineAvailable E V h n)
    (hE.subset hsub) (h n) (hh n)
  rw [fineSites_eq]
  apply Set.encard_ne_top_iff.mp
  rw [Metric.encard_maximalSeparatedSet hp]
  exact hp

 theorem fineSites_cover (E : Set X) (hE : TotallyBounded E) V h
    (hh : ∀ n,h n≠0) (n : ℕ) :
    ∀ x∈fineAvailable E V h n,∃ z∈fineSites E V h n,dist x z≤h n := by
  have hsub : fineAvailable E V h n⊆E := fun _ hx => hx.1.1
  have hp := packingNumber_ne_top_of_totallyBounded (fineAvailable E V h n)
    (hE.subset hsub) (h n) (hh n)
  intro x hx
  obtain ⟨z,hz,hxz⟩ := Metric.isCover_maximalSeparatedSet hp hx
  refine ⟨z,?_,?_⟩
  · rwa [fineSites_eq]
  · exact_mod_cast hxz

 theorem fineSites_separated (E : Set X) V h n :
    (fineSites E V h n).Pairwise (fun x y => (h n : ℝ)<dist x y) := by
  rw [fineSites_eq]
  intro x hx y hy hxy
  have hh := Metric.isSeparated_maximalSeparatedSet hx hy hxy
  change (h n : ℝ≥0∞)<edist x y at hh
  rw [edist_nndist,ENNReal.coe_lt_coe] at hh
  exact_mod_cast hh

 theorem fineSites_cross_separation (E : Set X) V h {j n : ℕ} (hjn : j<n)
    {x y : X} (hx : x∈fineSites E V h n) (hy : y∈fineSites E V h j) :
    3*(h j : ℝ)<dist x y := by
  have hnot := (fineSites_subset_available E V h n hx).2
  have hball : x∉Metric.closedBall y (3*(h j : ℝ)) := by
    intro hb
    apply hnot
    exact Set.mem_iUnion.mpr ⟨⟨j,hjn⟩,Or.inr (Set.mem_iUnion.mpr
      ⟨y,Set.mem_iUnion.mpr ⟨hy,hb⟩⟩)⟩
  exact lt_of_not_ge hball

end HarmonicMeasure.Approximation

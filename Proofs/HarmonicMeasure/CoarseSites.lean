module

public import HarmonicMeasure.SeparatedNets
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section


/-! Literal coarse centres: maximal k-separated points of E at distance
at least delta from F. Their finiteness, covering and separation are derived.
The Brownian oscillation choice of delta is a separate analytic step. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

def coarseAvailable (E F : Set X) (δ : ℝ) : Set X := E∩{x | δ≤Metric.infDist x F}
def coarseSites (E F : Set X) (δ : ℝ) (k : NNReal) : Set X :=
  Metric.maximalSeparatedSet k (coarseAvailable E F δ)

 theorem coarseSites_subset_available (E F : Set X) (δ : ℝ) (k : NNReal) :
    coarseSites E F δ k⊆coarseAvailable E F δ := Metric.maximalSeparatedSet_subset

 theorem isCompact_coarseAvailable (E F : Set X) (hE : IsCompact E) (δ : ℝ) :
    IsCompact (coarseAvailable E F δ) :=
  hE.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt F))

 theorem coarseSites_finite (E F : Set X) (hE : TotallyBounded E) (δ : ℝ)
    (k : NNReal) (hk : k≠0) : (coarseSites E F δ k).Finite := by
  have hp := packingNumber_ne_top_of_totallyBounded (coarseAvailable E F δ)
    (hE.subset inter_subset_left) k hk
  apply Set.encard_ne_top_iff.mp
  rw [coarseSites,Metric.encard_maximalSeparatedSet hp]
  exact hp

 theorem coarseSites_cover (E F : Set X) (hE : TotallyBounded E) (δ : ℝ)
    (k : NNReal) (hk : k≠0) :
    ∀ x∈coarseAvailable E F δ,∃ z∈coarseSites E F δ k,dist x z≤k := by
  have hp := packingNumber_ne_top_of_totallyBounded (coarseAvailable E F δ)
    (hE.subset inter_subset_left) k hk
  intro x hx
  obtain ⟨z,hz,hxz⟩ := Metric.isCover_maximalSeparatedSet hp hx
  exact ⟨z,hz,by exact_mod_cast hxz⟩

 theorem coarseSites_separated (E F : Set X) (δ : ℝ) (k : NNReal) :
    (coarseSites E F δ k).Pairwise (fun x y => (k : ℝ)<dist x y) := by
  intro x hx y hy hxy
  have hh := Metric.isSeparated_maximalSeparatedSet hx hy hxy
  change (k : ℝ≥0∞)<edist x y at hh
  rw [edist_nndist,ENNReal.coe_lt_coe] at hh
  exact_mod_cast hh

 theorem coarse_fine_separation (E F : Set X) (δ : ℝ) (k : NNReal)
    (hδ : 4*(k : ℝ)≤δ) (z y : X) (hz : z∈coarseSites E F δ k)
    (hy : ∃ u∈F,dist y u<k) : 3*(k : ℝ)<dist z y := by
  obtain ⟨u,hu,hyu⟩ := hy
  have hzF := (coarseSites_subset_available E F δ k hz).2
  have hzu : δ≤dist z u := hzF.trans (Metric.infDist_le_dist_of_mem hu)
  have htri := dist_triangle z y u
  nlinarith only [hδ,hyu,hzu,htri]

end HarmonicMeasure.Approximation

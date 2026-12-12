module

public import HarmonicMeasure.FineSites

@[expose] public section


/-! Points retained outside all earlier outer buffers are genuinely available
to the staged maximal separated sets used in the approximation. The removed
three-mesh closed neighbourhoods are accounted for literally. -/
noncomputable section
open Filter Set Function Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X]

 theorem mem_fineAvailable_of_outer_buffers (E : Set X) (V W : ℕ → Set X)
    (h : ℕ → NNReal) (n : ℕ) (x : X) (hxE : x∈E) (hxV : x∈V n)
    (hVW : ∀ j,V j⊆W j) (hout : ∀ j,j < n → x∉W j)
    (hdist : ∀ j,j < n → ∀ z∈V j,3*(h j : ℝ)<dist x z) :
    x∈fineAvailable E V h n := by
  refine ⟨⟨hxE,hxV⟩,?_⟩
  intro hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
  rcases hj with hj | hj
  · exact hout j j.isLt (hVW j hj)
  · obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hj
    obtain ⟨hzsite,hzball⟩ := Set.mem_iUnion.mp hz
    have hzV := (fineSites_subset_available E V h j hzsite).1.2
    exact (not_le_of_gt (hdist j j.isLt z hzV)) hzball

 theorem mem_fineAvailable_of_exponential_buffer (E : Set X) (V W : ℕ → Set X)
    (h : ℕ → NNReal) (hh : ∀ j,h j≠0) (n : ℕ) (x : X) (hxE : x∈E) (hxV : x∈V n)
    (hVW : ∀ j,V j⊆W j) (hout : ∀ j,j < n → x∉W j) (A : ℝ) (hA : 5≤A)
    (hbuffer : ∀ j,j < n → ∀ z∈V j,∀ y,y∉W j → (A-1)*(h j : ℝ)≤dist y z) :
    x∈fineAvailable E V h n := by
  apply mem_fineAvailable_of_outer_buffers E V W h n x hxE hxV hVW hout
  intro j hj z hz
  have hb := hbuffer j hj z hz x (hout j hj)
  have hp : (0 : ℝ)<h j := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (hh j))
  nlinarith only [hb,hp,hA]

 theorem fineSites_cover_of_exponential_buffer (E : Set X) (hE : TotallyBounded E)
    (V W : ℕ → Set X) (h : ℕ → NNReal) (hh : ∀ j,h j≠0)
    (n : ℕ) (x : X) (hxE : x∈E) (hxV : x∈V n)
    (hVW : ∀ j,V j⊆W j) (hout : ∀ j,j < n → x∉W j) (A : ℝ) (hA : 5≤A)
    (hbuffer : ∀ j,j < n → ∀ z∈V j,∀ y,y∉W j → (A-1)*(h j : ℝ)≤dist y z) :
    ∃ z∈fineSites E V h n,dist x z≤h n :=
  fineSites_cover E hE V h hh n x
    (mem_fineAvailable_of_exponential_buffer E V W h hh n x hxE hxV hVW hout A hA hbuffer)

 theorem fineSites_near_buffer_centres (E Z : Set X) (V : ℕ → Set X)
    (h : ℕ → NNReal) (n : ℕ) (b : ℝ)
    (hV : V n⊆⋃ z : Z,Metric.ball (z : X) b) :
    ∀ x∈fineSites E V h n,∃ z∈Z,dist x z<b := by
  intro x hx
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hV (fineSites_subset_available E V h n hx).1.2)
  exact ⟨z,z.property,hz⟩

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.ThinTriples
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section


/-! Actual open unions of point-dependent balls and a thin consecutive
buffer triple. The geometric buffer and2/N measure loss are conclusions,
with no assumed set-distance or thin-annulus estimate. -/
noncomputable section
open Filter Set Function MeasureTheory
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def ballUnion (Z : Set X) (r : Z → ℕ → ℝ) (a : ℕ) : Set X :=
  ⋃ z : Z,Metric.ball (z : X) (r z a)

 theorem isOpen_ballUnion (Z : Set X) (r : Z → ℕ → ℝ) (a : ℕ) :
    IsOpen (ballUnion Z r a) := isOpen_iUnion (fun _ => Metric.isOpen_ball)

 theorem ballUnion_monotone (Z : Set X) (r : Z → ℕ → ℝ)
    (hr : ∀ z,Monotone (r z)) : Monotone (ballUnion Z r) := by
  intro a b hab x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨z,Metric.ball_subset_ball (hr z hab) hz⟩

 theorem ballUnion_buffer (Z : Set X) (r : Z → ℕ → ℝ) (A h : ℝ)
    (hA : 1≤A) (a : ℕ) (hlower : ∀ z,h≤r z (a+1))
    (hgap : ∀ z,A*r z (a+1)≤r z (a+2)) :
    ∀ v∈ballUnion Z r (a+1),∀ w,w∉ballUnion Z r (a+2) → (A-1)*h≤dist w v := by
  intro v hv w hw
  obtain ⟨z,hvz⟩ := mem_iUnion.mp hv
  have hvdist : dist v (z : X)<r z (a+1) := hvz
  have hwdist : r z (a+2)≤dist w (z : X) := by
    apply le_of_not_gt
    intro hwz
    exact hw (mem_iUnion.mpr ⟨z,hwz⟩)
  have htri := dist_triangle w v (z : X)
  have hg := hgap z
  have hmul := mul_le_mul_of_nonneg_left (hlower z) (sub_nonneg.mpr hA)
  nlinarith only [hvdist,hwdist,htri,hg,hmul]

 theorem exists_open_thin_ball_triple (μ : Measure X) [IsProbabilityMeasure μ]
    (Z : Set X) (r : Z → ℕ → ℝ) (hr : ∀ z,Monotone (r z))
    (A h : ℝ) (hA : 1≤A) (hh : 0<h) (hlower : ∀ z a,h≤r z a)
    (N : ℕ) (hN : 0<N)
    (hgap : ∀ z a,a+1<3*N → A*r z a≤r z (a+1)) :
    ∃ a : ℕ,a+2<3*N ∧ IsOpen (ballUnion Z r a) ∧
      IsOpen (ballUnion Z r (a+1)) ∧ IsOpen (ballUnion Z r (a+2)) ∧
      Z⊆ballUnion Z r a ∧ ballUnion Z r a⊆ballUnion Z r (a+1) ∧
      ballUnion Z r (a+1)⊆ballUnion Z r (a+2) ∧
      μ (ballUnion Z r (a+2)\ballUnion Z r a)≤ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈ballUnion Z r (a+1),∀ w,w∉ballUnion Z r (a+2) → (A-1)*h≤dist w v := by
  have hm := ballUnion_monotone Z r hr
  obtain ⟨a,ha,hmass⟩ := exists_thin_nested_triple μ (ballUnion Z r)
    (fun a => (isOpen_ballUnion Z r a).measurableSet) hm N hN
  refine ⟨a,ha,isOpen_ballUnion Z r a,isOpen_ballUnion Z r (a+1),
    isOpen_ballUnion Z r (a+2),?_,hm (by omega),hm (by omega),hmass,?_⟩
  · intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hh.trans_le (hlower ⟨z,hz⟩ a))⟩
  · exact ballUnion_buffer Z r A h hA a (fun z => hlower z (a+1))
      (fun z => by simpa only [Nat.add_assoc] using hgap z (a+1) (by omega))

end HarmonicMeasure.Approximation

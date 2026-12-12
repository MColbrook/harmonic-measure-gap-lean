module

public import HarmonicMeasure.CapacityRadiusIntervals
public import HarmonicMeasure.FiniteRadiusBuffers

@[expose] public section


/-! Actual capacity sums construct open buffered covers with the source
2/N probability loss. All point-dependent radii, their exponential gaps,
and the annulus to discard are chosen in the proof. -/
noncomputable section
open Filter Set Function MeasureTheory
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem exists_capacity_buffered_cover (d : ℕ) (hd : 3≤d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E Z : Set (GridSpace d)) (p L N : ℕ) (hN : 0<N)
    (w : ℝ) (hDw : capacityWeightBound d≤w)
    (htotal : ∀ x∈Z,ENNReal.ofReal (10*(N : ℝ)*w)≤
      ∑ j∈Finset.Icc p (p+L),normalizedCapacityTerm d E x 1 j) :
    ∃ U V W : Set (GridSpace d),IsOpen U ∧ IsOpen V ∧ IsOpen W ∧
      Z⊆U ∧ U⊆V ∧ V⊆W ∧ W⊆⋃ z : Z,Metric.ball (z : GridSpace d) (dyadicRadius p) ∧
      μ (W\U)≤ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈V,∀ y,y∉W →
        ((2 : ℝ)^(w/capacityWeightBound d)-1)*dyadicRadius (p+L)≤dist y v := by
  have hex (z : Z) := exists_capacity_radius_intervals d hd E (z : GridSpace d)
    p L N hN w hDw (htotal z z.property)
  let m (z : Z) : Fin (3*N+1) → ℕ := (hex z).choose
  let ρ (z : Z) (i : Fin (3*N+1)) := dyadicRadius (p+L-m z i)
  have hmono : ∀ z,Monotone (ρ z) := fun z => (hex z).choose_spec.2.2.1.monotone
  have hbound : ∀ z i,dyadicRadius (p+L)≤ρ z i ∧ ρ z i≤dyadicRadius p := by
    intro z i
    exact ⟨((hex z).choose_spec.2.2.2.1 i).2.1,((hex z).choose_spec.2.2.2.1 i).2.2⟩
  have hgap : ∀ z i j,i < j → (2 : ℝ)^(w/capacityWeightBound d)*ρ z i≤ρ z j := by
    intro z i j hij
    exact (le_div_iff₀ ((hex z).choose_spec.2.2.2.1 i).1).mp
      (((hex z).choose_spec.2.2.2.2 i j hij).1)
  have hD := capacityWeightBound_pos d hd
  have hw : 0≤w := le_trans hD.le hDw
  have hA : (1 : ℝ)≤(2 : ℝ)^(w/capacityWeightBound d) :=
    Real.one_le_rpow (by norm_num) (div_nonneg hw hD.le)
  exact exists_open_buffered_cover_of_finite_radii μ Z N hN ρ hmono
    ((2 : ℝ)^(w/capacityWeightBound d)) (dyadicRadius (p+L)) (dyadicRadius p)
    hA (dyadicRadius_pos _) hbound hgap

end HarmonicMeasure.Approximation

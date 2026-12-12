module

public import HarmonicMeasure.CapacityRadiusIntervals
public import HarmonicMeasure.FiniteRadiusBuffers

@[expose] public section


/-! A strengthened genuine buffer certificate retains the actual selected
integer levels, every capacity interval, exponential radius gap and the
actual thin triple index. The earlier geometry-only buffer statements remain
unchanged; no hitting or energy conclusion is a field of this certificate. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

structure CapacityRadiusCertificate (d : ℕ) (μ : Measure (GridSpace d))
    (E Z : Set (GridSpace d)) (p L N : ℕ) (w : ℝ) where
  offset : Z → Fin (3*N+1) → ℕ
  offset_le : ∀ z i,offset z i ≤ L
  offset_strict : ∀ z,StrictMono (offset z)
  radius_strict : ∀ z,StrictMono (fun i => dyadicRadius (p+L-offset z i))
  radius_bounds : ∀ z i,0 < dyadicRadius (p+L-offset z i) ∧
    dyadicRadius (p+L) ≤ dyadicRadius (p+L-offset z i) ∧
    dyadicRadius (p+L-offset z i) ≤ dyadicRadius p
  radius_gap : ∀ z i j,i < j → (2 : ℝ)^(w/capacityWeightBound d)*
    dyadicRadius (p+L-offset z i) ≤ dyadicRadius (p+L-offset z j)
  capacity_interval : ∀ z i j,i < j → ENNReal.ofReal w ≤
    ∑ r∈Finset.Icc (p+L-offset z j) (p+L-offset z i),normalizedCapacityTerm d E (z : GridSpace d) 1 r
  triple : ℕ
  triple_lt : triple+2 < 3*N
  annulus_mass : μ (ballUnion Z (fun z => clippedRadius N
      (fun i => dyadicRadius (p+L-offset z i))) (triple+2)\
      ballUnion Z (fun z => clippedRadius N (fun i => dyadicRadius (p+L-offset z i))) triple) ≤
    ENNReal.ofReal (2/(N : ℝ))

namespace CapacityRadiusCertificate
variable {d p L N : ℕ} {μ : Measure (GridSpace d)} {E Z : Set (GridSpace d)} {w : ℝ}

 def radius (C : CapacityRadiusCertificate d μ E Z p L N w) (z : Z) (a : ℕ) : ℝ :=
  clippedRadius N (fun i => dyadicRadius (p+L-C.offset z i)) a
 def inner (C : CapacityRadiusCertificate d μ E Z p L N w) : Set (GridSpace d) := ballUnion Z C.radius C.triple
 def middle (C : CapacityRadiusCertificate d μ E Z p L N w) : Set (GridSpace d) := ballUnion Z C.radius (C.triple+1)
 def outer (C : CapacityRadiusCertificate d μ E Z p L N w) : Set (GridSpace d) := ballUnion Z C.radius (C.triple+2)

 theorem geometric_buffers (C : CapacityRadiusCertificate d μ E Z p L N w)
    (hd : 3 ≤ d) (hDw : capacityWeightBound d ≤ w) :
    IsOpen C.inner ∧ IsOpen C.middle ∧ IsOpen C.outer ∧ Z⊆C.inner ∧
      C.inner⊆C.middle ∧ C.middle⊆C.outer ∧
      C.outer⊆⋃ z : Z,Metric.ball (z : GridSpace d) (dyadicRadius p) ∧
      μ (C.outer\C.inner) ≤ ENNReal.ofReal (2/(N : ℝ)) ∧
      ∀ v∈C.middle,∀ y,y∉C.outer →
        ((2 : ℝ)^(w/capacityWeightBound d)-1)*dyadicRadius (p+L) ≤ dist y v := by
  have hD := capacityWeightBound_pos d hd
  have hw : 0 ≤ w := hD.le.trans hDw
  have hA : (1 : ℝ) ≤ (2 : ℝ)^(w/capacityWeightBound d) :=
    Real.one_le_rpow (by norm_num) (div_nonneg hw hD.le)
  have hmono (z : Z) : Monotone (C.radius z) :=
    clippedRadius_monotone N _ (C.radius_strict z).monotone
  have hbound (z : Z) (a : ℕ) : dyadicRadius (p+L) ≤ C.radius z a ∧ C.radius z a ≤ dyadicRadius p :=
    (C.radius_bounds z ⟨min a (3*N),by omega⟩).2
  refine ⟨isOpen_ballUnion Z C.radius C.triple,isOpen_ballUnion Z C.radius (C.triple+1),
    isOpen_ballUnion Z C.radius (C.triple+2),?_,
    ballUnion_monotone Z C.radius hmono (by omega),
    ballUnion_monotone Z C.radius hmono (by omega),?_,C.annulus_mass,?_⟩
  · intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self
      ((dyadicRadius_pos (p+L)).trans_le (hbound ⟨z,hz⟩ C.triple).1)⟩
  · intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨z,Metric.ball_subset_ball (hbound z (C.triple+2)).2 hz⟩
  · apply ballUnion_buffer Z C.radius ((2 : ℝ)^(w/capacityWeightBound d)) (dyadicRadius (p+L)) hA C.triple
      (fun z => (hbound z (C.triple+1)).1)
    intro z
    dsimp only [radius]
    rw [clippedRadius_eq N _ (C.triple+1) (by have := C.triple_lt;omega),
      clippedRadius_eq N _ (C.triple+2) (by have := C.triple_lt;omega)]
    exact C.radius_gap z ⟨C.triple+1,by have := C.triple_lt;omega⟩
      ⟨C.triple+2,by have := C.triple_lt;omega⟩ (by simp)
end CapacityRadiusCertificate

 theorem exists_capacity_radius_certificate (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (GridSpace d)) [IsProbabilityMeasure μ]
    (E Z : Set (GridSpace d)) (p L N : ℕ) (hN : 0 < N)
    (w : ℝ) (hDw : capacityWeightBound d ≤ w)
    (htotal : ∀ x∈Z,ENNReal.ofReal (10*(N : ℝ)*w) ≤
      ∑ j∈Finset.Icc p (p+L),normalizedCapacityTerm d E x 1 j) :
    Nonempty (CapacityRadiusCertificate d μ E Z p L N w) := by
  have hex (z : Z) := exists_capacity_radius_intervals d hd E (z : GridSpace d)
    p L N hN w hDw (htotal z z.property)
  let m (z : Z) : Fin (3*N+1) → ℕ := (hex z).choose
  let ρ (z : Z) (i : Fin (3*N+1)) := dyadicRadius (p+L-m z i)
  let r (z : Z) := clippedRadius N (ρ z)
  have hmono : ∀ z,Monotone (ρ z) := fun z => (hex z).choose_spec.2.2.1.monotone
  have hbound : ∀ z i,dyadicRadius (p+L) ≤ ρ z i ∧ ρ z i ≤ dyadicRadius p := by
    intro z i
    exact ((hex z).choose_spec.2.2.2.1 i).2
  have hgap : ∀ z i j,i < j → (2 : ℝ)^(w/capacityWeightBound d)*ρ z i ≤ ρ z j := by
    intro z i j hij
    exact (le_div_iff₀ ((hex z).choose_spec.2.2.2.1 i).1).mp
      (((hex z).choose_spec.2.2.2.2 i j hij).1)
  have hr : ∀ z,Monotone (r z) := fun z => clippedRadius_monotone N (ρ z) (hmono z)
  have hlower : ∀ z a,dyadicRadius (p+L) ≤ r z a := fun z a =>
    (hbound z ⟨min a (3*N),by omega⟩).1
  have hstep : ∀ z a,a+1 < 3*N → (2 : ℝ)^(w/capacityWeightBound d)*r z a ≤ r z (a+1) := by
    intro z a ha
    dsimp only [r]
    rw [clippedRadius_eq N (ρ z) a (by omega),clippedRadius_eq N (ρ z) (a+1) (by omega)]
    exact hgap z ⟨a,by omega⟩ ⟨a+1,by omega⟩ (by simp)
  have hD := capacityWeightBound_pos d hd
  have hA : (1 : ℝ) ≤ (2 : ℝ)^(w/capacityWeightBound d) :=
    Real.one_le_rpow (by norm_num) (div_nonneg (hD.le.trans hDw) hD.le)
  obtain ⟨a,ha,_hU,_hV,_hW,_hZU,_hUV,_hVW,hmass,_hbuffer⟩ :=
    exists_open_thin_ball_triple μ Z r hr ((2 : ℝ)^(w/capacityWeightBound d))
      (dyadicRadius (p+L)) hA (dyadicRadius_pos _) hlower N hN hstep
  exact ⟨⟨m,(fun z => (hex z).choose_spec.1),(fun z => (hex z).choose_spec.2.1),
    (fun z => (hex z).choose_spec.2.2.1),(fun z => (hex z).choose_spec.2.2.2.1),
    hgap,(fun z i j hij => ((hex z).choose_spec.2.2.2.2 i j hij).2),a,ha,hmass⟩⟩

end HarmonicMeasure.Approximation

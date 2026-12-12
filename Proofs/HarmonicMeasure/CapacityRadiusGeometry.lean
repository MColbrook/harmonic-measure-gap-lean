module

public import HarmonicMeasure.PhysicalCapacityCertificate

@[expose] public section


/-! Extended radius bounds and genuine successor gaps of the retained
certificate, including its clipped natural indices. A nonempty class is
used explicitly before identifying p+(q-p) with q. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
namespace CapacityRadiusCertificate
variable {d p L N : ℕ} {μ : Measure (GridSpace d)} {E Z : Set (GridSpace d)} {w : ℝ}

theorem radius_bounds_extended (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) (a : ℕ) :
    0 < C.radius z a ∧ dyadicRadius (p+L) ≤ C.radius z a ∧ C.radius z a ≤ dyadicRadius p :=
  C.radius_bounds z ⟨min a (3*N),by omega⟩

theorem radius_successor_gap (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) (a : ℕ) (ha : a+1 ≤ 3*N) :
    (2 : ℝ)^(w/capacityWeightBound d)*C.radius z a ≤ C.radius z (a+1) := by
  dsimp only [radius]
  rw [clippedRadius_eq N _ a (by omega),clippedRadius_eq N _ (a+1) ha]
  exact C.radius_gap z ⟨a,by omega⟩ ⟨a+1,by omega⟩ (by simp)

theorem two_mul_radius_le_successor (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) (a : ℕ) (ha : a+1 ≤ 3*N)
    (hA : (2 : ℝ) ≤ (2 : ℝ)^(w/capacityWeightBound d)) :
    2*C.radius z a ≤ C.radius z (a+1) :=
  (mul_le_mul_of_nonneg_right hA (C.radius_bounds_extended z a).1.le).trans
    (C.radius_successor_gap z a ha)
end CapacityRadiusCertificate

namespace PhysicalCapacityCertificate
variable {d n M bwidth J N : ℕ} {μ : Measure (GridSpace d)}
  {E G : Set (GridSpace d)} {w : ℝ}

theorem radius_ge_physical_small (C : PhysicalCapacityCertificate d μ E G n M bwidth J N w)
    (i : Fin J) (z : C.classes i) (a : ℕ) :
    physicalBandSmallRadius n M bwidth i ≤ (C.radii i).radius z a := by
  have hOrder := C.nonempty_order i ⟨z,z.property⟩
  have hadd := Nat.add_sub_of_le hOrder
  have hb := ((C.radii i).radius_bounds_extended z a).2.1
  simpa only [hadd,physicalBandSmallRadius] using hb

end PhysicalCapacityCertificate
end HarmonicMeasure.Approximation

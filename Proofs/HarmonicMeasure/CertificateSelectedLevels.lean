module

public import HarmonicMeasure.CapacityRadiusGeometry

@[expose] public section


/-! Literal integer levels of the retained radius certificate. These
identities expose the actual capacity sum between the selected endpoints. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
namespace CapacityRadiusCertificate
variable {d p L N : ℕ} {μ : Measure (GridSpace d)} {E Z : Set (GridSpace d)} {w : ℝ}

def selectedLevel (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) (a : ℕ) : ℕ := p+L-C.offset z ⟨min a (3*N),by omega⟩

@[simp] theorem radius_eq_dyadic_selectedLevel
    (C : CapacityRadiusCertificate d μ E Z p L N w) (z : Z) (a : ℕ) :
    C.radius z a=dyadicRadius (C.selectedLevel z a) := rfl

theorem selectedLevel_bounds (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) (a : ℕ) : p ≤ C.selectedLevel z a ∧ C.selectedLevel z a ≤ p+L := by
  have h := C.offset_le z ⟨min a (3*N),by omega⟩
  dsimp only [selectedLevel]
  omega

theorem selectedLevel_antitone (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) : Antitone (C.selectedLevel z) := by
  intro a b hab
  have hIndex : (⟨min a (3*N),by omega⟩ : Fin (3*N+1)) ≤
      ⟨min b (3*N),by omega⟩ := min_le_min_right _ hab
  have h := (C.offset_strict z).monotone hIndex
  dsimp only [selectedLevel]
  omega

theorem capacity_between_selectedLevels
    (C : CapacityRadiusCertificate d μ E Z p L N w)
    (z : Z) (a b : ℕ) (hab : a < b) (hb : b ≤ 3*N) :
    ENNReal.ofReal w ≤ ∑ j∈Finset.Icc (C.selectedLevel z b) (C.selectedLevel z a),
      normalizedCapacityTerm d E (z : GridSpace d) 1 j := by
  simpa only [selectedLevel,Nat.min_eq_left hb,
    Nat.min_eq_left (show a ≤ 3*N by omega)] using
    C.capacity_interval z ⟨a,by omega⟩ ⟨b,by omega⟩ hab

end CapacityRadiusCertificate

theorem dyadicRadius_succ (j : ℕ) : dyadicRadius (j+1)=dyadicRadius j/2 := by
  dsimp only [dyadicRadius]
  rw [pow_succ]
  ring

theorem trimmed_dyadic_radius_bounds (a b j : ℕ) (h : ℝ)
    (hj : j∈Finset.Icc (a+6) (b-6)) (hh : h ≤ dyadicRadius b) :
    dyadicRadius j ≤ dyadicRadius a/2 ∧ 2*h ≤ dyadicRadius j := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
  have hupper := dyadicRadius_antitone (show a+1 ≤ j by omega)
  rw [dyadicRadius_succ] at hupper
  have hlower := dyadicRadius_antitone (show j+1 ≤ b by omega)
  rw [dyadicRadius_succ] at hlower
  exact ⟨hupper,by linarith only [hh,hlower]⟩

end HarmonicMeasure.Approximation

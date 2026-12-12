module

public import HarmonicMeasure.PhysicalFineSites

@[expose] public section


/-! Literal physical fine mesh order and global bounds. Clipping the last
band to M preserves monotonicity and the interval [2^(-M),2^(-n)]. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation

 theorem physicalBandMesh_antitone {J : ℕ} (n M bw : ℕ) :
    Antitone (physicalBandMesh (J := J) n M bw) := by
  intro i j hij
  apply NNReal.coe_le_coe.mp
  change dyadicRadius (min M (n+(j.val+1)*bw-1))≤dyadicRadius (min M (n+(i.val+1)*bw-1))
  apply dyadicRadius_antitone
  apply min_le_min_left
  exact Nat.sub_le_sub_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right bw (Nat.add_le_add_right hij 1)) n) 1

 theorem physicalBandMesh_lower {J : ℕ} (n M bw : ℕ) (i : Fin J) :
    dyadicRadius M≤(physicalBandMesh n M bw i : ℝ) :=
  dyadicRadius_antitone (min_le_left _ _)

 theorem physicalBandMesh_upper {J : ℕ} (n M bw : ℕ) (hnM : n≤M) (hbw : 0<bw) (i : Fin J) :
    (physicalBandMesh n M bw i : ℝ)≤dyadicRadius n := by
  apply dyadicRadius_antitone
  apply le_min hnM
  have hp : 0<(i.val+1)*bw := Nat.mul_pos (by omega) hbw
  omega

 theorem physicalBandLargeRadius_upper {J : ℕ} (n bw : ℕ) (i : Fin J) :
    physicalBandLargeRadius n bw i≤dyadicRadius n :=
  dyadicRadius_antitone (Nat.le_add_right _ _)

end HarmonicMeasure.Approximation

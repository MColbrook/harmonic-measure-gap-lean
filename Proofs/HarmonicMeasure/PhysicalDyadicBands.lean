module

public import HarmonicMeasure.DyadicBands

@[expose] public section


/-! Literal nonoverlapping finite bands of source levels, with the final
level clipped to the original endpoint. Their smallest radius is exactly
the radius of the actual last level, not a one-step enclosure surrogate. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

def physicalBandStart {J : ℕ} (n w : ℕ) (i : Fin J) : ℕ := n+i.val*w

def physicalBandLastLevel {J : ℕ} (n M w : ℕ) (i : Fin J) : ℕ :=
  min M (n+(i.val+1)*w-1)

def physicalBandLevels {J : ℕ} (n M w : ℕ) (i : Fin J) : Finset ℕ :=
  Finset.Icc (physicalBandStart n w i) (physicalBandLastLevel n M w i)

def physicalBandSmallRadius {J : ℕ} (n M w : ℕ) (i : Fin J) : ℝ :=
  dyadicRadius (physicalBandLastLevel n M w i)

def physicalBandLargeRadius {J : ℕ} (n w : ℕ) (i : Fin J) : ℝ :=
  dyadicRadius (physicalBandStart n w i)

 theorem levelBandIndex_eq_of_mem (n w J : ℕ) (hw : 0< w) (hJ : 0< J)
    (i : Fin J) {k : ℕ} (hk : k∈dyadicBandLevels n w i) :
    levelBandIndex n w J hJ k=i := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hk
  have hkn : n≤k := by omega
  have hL : i.val*w≤k-n := by omega
  have hU : k-n<(i.val+1)*w := by omega
  have hqL : i.val≤(k-n)/w := by
    by_contra h
    have hh := (Nat.div_lt_iff_lt_mul hw).mp (lt_of_not_ge h)
    omega
  have hqU : (k-n)/w< i.val+1 := (Nat.div_lt_iff_lt_mul hw).mpr hU
  have heq : (k-n)/w=i.val := by omega
  apply Fin.ext
  dsimp only [levelBandIndex]
  rw [heq]
  exact min_eq_left (by have := i.isLt;omega)

 theorem levelBandFiber_eq_physicalBand (n M w J : ℕ) (hw : 0< w) (hJ : 0< J)
    (hcover : M< n+J*w) (i : Fin J) :
    (Finset.Icc n M).filter (fun k => levelBandIndex n w J hJ k=i)=
      physicalBandLevels n M w i := by
  ext k
  constructor
  · intro hk
    obtain ⟨hkI,hindex⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkn,hkM⟩ := Finset.mem_Icc.mp hkI
    have hb := mem_dyadicBandLevels_index n w J hw hJ M hcover hkn hkM
    rw [hindex] at hb
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hb
    change k∈Finset.Icc (n+i.val*w) (min M (n+(i.val+1)*w-1))
    exact Finset.mem_Icc.mpr ⟨hlo,le_min hkM (by omega)⟩
  · intro hk
    change k∈Finset.Icc (n+i.val*w) (min M (n+(i.val+1)*w-1)) at hk
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
    have hkM : k≤M := (le_min_iff.mp hhi).1
    have hkE : k≤n+(i.val+1)*w-1 := (le_min_iff.mp hhi).2
    have hEq : n+(i.val+1)*w=(n+i.val*w)+w := by ring
    have hEnd : 0< n+(i.val+1)*w := by omega
    have hkn : n≤k := by omega
    have hb : k∈dyadicBandLevels n w i := Finset.mem_Ico.mpr ⟨hlo,by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkn,hkM⟩,
      levelBandIndex_eq_of_mem n w J hw hJ i hb⟩

 theorem physicalBand_radius_ratio {J : ℕ} (n M w : ℕ) (i : Fin J)
    (η : ℝ) (hw : (w : ℝ)≤η*(n : ℝ)+2) :
    physicalBandLargeRadius n w i/physicalBandSmallRadius n M w i≤
      (2 : ℝ)^(η*(n : ℝ)+2) := by
  have hb := dyadicBand_radius_ratio n w i η hw
  change dyadicRadius (n+i.val*w)/dyadicRadius (n+(i.val+1)*w)≤_ at hb
  have hh := (div_le_iff₀ (dyadicRadius_pos (n+(i.val+1)*w))).mp hb
  have hlast : physicalBandLastLevel n M w i≤n+(i.val+1)*w :=
    (min_le_right _ _).trans (Nat.sub_le _ _)
  have hrad := dyadicRadius_antitone hlast
  apply (div_le_iff₀ (dyadicRadius_pos (physicalBandLastLevel n M w i))).mpr
  exact hh.trans (mul_le_mul_of_nonneg_left hrad (Real.rpow_nonneg (by norm_num) _))

 theorem physicalBand_radius_order {J : ℕ} (n M w : ℕ) {i k : Fin J} (hik : i < k) :
    physicalBandLargeRadius n w k≤physicalBandSmallRadius n M w i := by
  apply dyadicRadius_antitone
  have hi : i.val+1≤k.val := hik
  exact ((min_le_right _ _).trans (Nat.sub_le _ _)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right w hi) n)

 theorem physicalBand_radius_bounds {J : ℕ} (n M w : ℕ) (i : Fin J)
    {k : ℕ} (hk : k∈physicalBandLevels n M w i) :
    0< physicalBandSmallRadius n M w i ∧
      dyadicRadius M≤physicalBandSmallRadius n M w i ∧
      physicalBandSmallRadius n M w i≤dyadicRadius k ∧
      dyadicRadius k≤physicalBandLargeRadius n w i ∧
      physicalBandLargeRadius n w i≤dyadicRadius n := by
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hk
  exact ⟨dyadicRadius_pos _,dyadicRadius_antitone (min_le_left _ _),
    dyadicRadius_antitone hhi,dyadicRadius_antitone hlo,
    dyadicRadius_antitone (Nat.le_add_right _ _)⟩

 theorem physicalBand_small_le_large_of_nonempty {J : ℕ} (n M w : ℕ) (i : Fin J)
    (h : (physicalBandLevels n M w i).Nonempty) :
    physicalBandSmallRadius n M w i≤physicalBandLargeRadius n w i := by
  obtain ⟨k,hk⟩ := h
  have hh := physicalBand_radius_bounds n M w i hk
  exact hh.2.2.1.trans hh.2.2.2.1

end HarmonicMeasure.Approximation

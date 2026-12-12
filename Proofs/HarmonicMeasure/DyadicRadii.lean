module

public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section


/-! Genuine dyadic radii and a comparable fine level for every positive ball
radius below a given dyadic radius. The selected level is at least the source
level, its radius is in [r,2r), and its grid-scale ball cover condition is proved. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

def dyadicRadius (j : ℕ) : ℝ := (1/2 : ℝ)^j

 theorem dyadicRadius_pos (j : ℕ) : 0<dyadicRadius j := by unfold dyadicRadius;positivity

 theorem dyadicRadius_eq_zpow (j : ℕ) : dyadicRadius j=(2 : ℝ)^(-((j : ℤ))) := by
  rw [zpow_neg,zpow_natCast]
  simp only [dyadicRadius,one_div,inv_pow]

 theorem dyadicRadius_antitone : Antitone dyadicRadius := by
  apply antitone_nat_of_succ_le
  intro j
  dsimp only [dyadicRadius]
  rw [pow_succ]
  have hpos : 0≤(1/2 : ℝ)^j := by positivity
  linarith

 theorem exists_comparable_dyadic_level (j : ℕ) (r : ℝ) (hr : 0<r) (hrj : r≤dyadicRadius j) :
    ∃ k : ℕ,j≤k ∧ r≤dyadicRadius k ∧ dyadicRadius k<2*r ∧ (2 : ℝ)^k*r≤1 := by
  have hlim : Tendsto dyadicRadius atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)<1)
  have hex : ∃ N : ℕ,dyadicRadius N<r := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
    exact ⟨N,hN N le_rfl⟩
  let N := Nat.find hex
  have hspec : dyadicRadius N<r := Nat.find_spec hex
  have hjN : j<N := by
    by_contra h
    have hb := dyadicRadius_antitone (le_of_not_gt h)
    exact not_lt_of_ge (hrj.trans hb) hspec
  have hNpos : 0<N := (Nat.zero_le j).trans_lt hjN
  let k := N-1
  have hkN : k<N := by dsimp [k];omega
  have hkr : r≤dyadicRadius k := le_of_not_gt (Nat.find_min hex hkN)
  have hNk : N=k+1 := by dsimp [k];omega
  have hrec : dyadicRadius (k+1)=dyadicRadius k/2 := by
    dsimp [dyadicRadius]
    rw [pow_succ]
    ring
  have hclose : dyadicRadius k<2*r := by rw [hNk,hrec] at hspec;linarith
  have hp : (0 : ℝ)<2^k := by positivity
  have hprod : (2 : ℝ)^k*dyadicRadius k=1 := by
    dsimp only [dyadicRadius]
    rw [div_pow,one_pow]
    field_simp
  refine ⟨k,by dsimp [k];omega,hkr,hclose,?_⟩
  exact (mul_le_mul_of_nonneg_left hkr hp.le).trans_eq hprod

end HarmonicMeasure.Approximation

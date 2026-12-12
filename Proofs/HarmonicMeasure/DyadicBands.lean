module

public import HarmonicMeasure.DyadicRadii
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section


/-! Actual finite bands of dyadic levels, with a fixed number of bands and
the source radius ratio 2^(eta*n+2). All positive integer widths and the
covering index are constructed, rather than supplied as a band premise. -/
noncomputable section
open Filter Set Function
open scoped Topology
namespace HarmonicMeasure.Approximation

 theorem exists_dyadic_band_parameters (C0 : ℕ) (η : ℝ) (hη : 0<η) :
    ∃ J : ℕ,0<J ∧ (J : ℝ)≤((C0 : ℝ)+1)/η+2 ∧
      ∃ w : ℕ → ℕ,(∀ n,0<w n ∧ (w n : ℝ)≤η*(n : ℝ)+2) ∧
        ∀ n : ℕ,0<n → C0*n<n+J*w n := by
  let J : ℕ := Nat.ceil (((C0 : ℝ)+1)/η)+1
  let w : ℕ → ℕ := fun n => Nat.ceil (η*(n : ℝ))+1
  have hJpos : 0<J := by dsimp [J];omega
  have ha : 0≤((C0 : ℝ)+1)/η := by positivity
  have hceil := Nat.le_ceil (((C0 : ℝ)+1)/η)
  have hJη : (C0 : ℝ)+1<(J : ℝ)*η := by
    have hh := (div_le_iff₀ hη).mp hceil
    dsimp only [J]
    push_cast
    nlinarith only [hh,hη]
  have hJbound : (J : ℝ)≤((C0 : ℝ)+1)/η+2 := by
    have hh := Nat.ceil_lt_add_one ha
    dsimp only [J]
    push_cast
    linarith only [hh]
  refine ⟨J,hJpos,hJbound,w,?_,?_⟩
  · intro n
    refine ⟨by dsimp [w];omega,?_⟩
    have hh := Nat.ceil_lt_add_one (mul_nonneg hη.le (Nat.cast_nonneg n))
    dsimp only [w]
    push_cast
    linarith only [hh]
  · intro n hn
    have hnp : (0 : ℝ)<n := by exact_mod_cast hn
    have hw : η*(n : ℝ)≤(w n : ℝ) := by
      have hh := Nat.le_ceil (η*(n : ℝ))
      dsimp only [w]
      push_cast
      linarith only [hh]
    have hh := mul_lt_mul_of_pos_right hJη hnp
    have hh2 := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg J)
    have hreal : (C0 : ℝ)*(n : ℝ)<(n : ℝ)+(J : ℝ)*(w n : ℝ) := by
      nlinarith only [hh,hh2,hnp]
    exact_mod_cast hreal

def levelBandIndex (n w J : ℕ) (hJ : 0<J) (k : ℕ) : Fin J :=
  ⟨min ((k-n)/w) (J-1),lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hJ (by decide))⟩

def dyadicBandLevels {J : ℕ} (n w : ℕ) (i : Fin J) : Finset ℕ :=
  Finset.Ico (n+i.val*w) (n+(i.val+1)*w)

def bandSmallRadius {J : ℕ} (n w : ℕ) (i : Fin J) : ℝ :=
  dyadicRadius (n+(i.val+1)*w)

def bandLargeRadius {J : ℕ} (n w : ℕ) (i : Fin J) : ℝ :=
  dyadicRadius (n+i.val*w)

 theorem mem_dyadicBandLevels_index (n w J : ℕ) (hw : 0<w) (hJ : 0<J)
    (M : ℕ) (hcover : M<n+J*w) {k : ℕ} (hkn : n≤k) (hkM : k≤M) :
    k∈dyadicBandLevels n w (levelBandIndex n w J hJ k) := by
  have hq : (k-n)/w<J := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
  have hi : (levelBandIndex n w J hJ k).val=(k-n)/w := by
    dsimp only [levelBandIndex]
    exact min_eq_left (by omega)
  have hlo := Nat.div_mul_le_self (k-n) w
  have hhi : k-n<((k-n)/w+1)*w :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  change k∈Finset.Ico _ _
  rw [hi]
  apply Finset.mem_Ico.mpr
  constructor <;>omega

 theorem dyadicBand_radius_bounds {J : ℕ} (n w : ℕ) (i : Fin J)
    {k : ℕ} (hk : k∈dyadicBandLevels n w i) :
    0<bandSmallRadius n w i ∧ bandSmallRadius n w i≤dyadicRadius k ∧
      dyadicRadius k≤bandLargeRadius n w i := by
  have h := Finset.mem_Ico.mp hk
  exact ⟨dyadicRadius_pos _,dyadicRadius_antitone (Nat.le_of_lt h.2),
    dyadicRadius_antitone h.1⟩

 theorem dyadicBand_radius_ratio {J : ℕ} (n w : ℕ) (i : Fin J)
    (η : ℝ) (hw : (w : ℝ)≤η*(n : ℝ)+2) :
    bandLargeRadius n w i/bandSmallRadius n w i≤(2 : ℝ)^(η*(n : ℝ)+2) := by
  have heq : bandLargeRadius n w i/bandSmallRadius n w i=(2 : ℝ)^w := by
    dsimp only [bandLargeRadius,bandSmallRadius,dyadicRadius]
    rw [show n+(i.val+1)*w=(n+i.val*w)+w by ring,
      div_pow,one_pow,div_pow,one_pow,pow_add]
    field_simp <;>simp only [pow_add,mul_assoc]
  rw [heq,←Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw

 theorem dyadicBand_radius_order {J : ℕ} (n w : ℕ) {i k : Fin J} (hik : i < k) :
    bandLargeRadius n w k≤bandSmallRadius n w i := by
  apply dyadicRadius_antitone
  have hi : i.val+1≤k.val := by exact hik
  exact Nat.add_le_add_left (Nat.mul_le_mul_right w hi) n

end HarmonicMeasure.Approximation

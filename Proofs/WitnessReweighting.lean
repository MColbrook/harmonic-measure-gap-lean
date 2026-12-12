module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section


/-! Section7 finite witness reweighting. Every zero reference weight is
retained with the literal real division-by-zero convention. These are finite
algebra lemmas, not assumed Brownian hit-matching or source-law conclusions. -/
noncomputable section
open scoped BigOperators
namespace HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 600000

def reweightedWitness {I : Type*} (p q w : I → ℝ) (i : I) : ℝ := q i/p i*w i

theorem reweightedWitness_nonnegative {I : Type*} (p q w : I → ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (i : I) :
    0≤reweightedWitness p q w i := mul_nonneg (div_nonneg (hq i) (hp i)) (hw i)

theorem reweightedWitness_le_digit {I : Type*} (p q w : I → ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i) (i : I) :
    reweightedWitness p q w i≤q i := by
  by_cases hp0 : p i=0
  · simp only [reweightedWitness,hp0,div_zero,zero_mul]
    exact hq i
  have hpPos : 0<p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
  calc
    reweightedWitness p q w i≤(q i/p i)*p i :=
      mul_le_mul_of_nonneg_left (hwp i) (div_nonneg (hq i) hpPos.le)
    _=q i := div_mul_cancel₀ _ hp0

theorem reweightedWitness_lower {I : Type*} (p q w : I → ℝ) (a : ℝ)
    (hp : ∀i,0≤p i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hLower : ∀i,a*p i≤q i) (i : I) : a*w i≤reweightedWitness p q w i := by
  by_cases hp0 : p i=0
  · have hw0 : w i=0 := le_antisymm (by simpa only [hp0] using hwp i) (hw i)
    simp only [reweightedWitness,hp0,hw0,div_zero,zero_mul,mul_zero,le_refl]
  have hpPos : 0<p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hpPos).mpr (hLower i)) (hw i)

theorem reweightedWitness_upper {I : Type*} (p q w : I → ℝ) (b : ℝ)
    (hp : ∀i,0≤p i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hUpper : ∀i,q i≤b*p i) (i : I) : reweightedWitness p q w i≤b*w i := by
  by_cases hp0 : p i=0
  · have hw0 : w i=0 := le_antisymm (by simpa only [hp0] using hwp i) (hw i)
    simp only [reweightedWitness,hp0,hw0,div_zero,zero_mul,mul_zero,le_refl]
  have hpPos : 0<p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hpPos).mpr (hUpper i)) (hw i)

theorem reweightedWitness_gap_upper {I : Type*} (p q w : I → ℝ) (b : ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hUpper : ∀i,q i≤b*p i) (i : I) :
    q i-reweightedWitness p q w i≤b*(p i-w i) := by
  by_cases hp0 : p i=0
  · have hw0 : w i=0 := le_antisymm (by simpa only [hp0] using hwp i) (hw i)
    have hq0 : q i=0 := le_antisymm (by simpa only [hp0,mul_zero] using hUpper i) (hq i)
    simp only [reweightedWitness,hp0,hw0,hq0,div_zero,zero_mul,mul_zero,sub_zero,le_refl]
  have hpPos : 0<p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
  calc
    q i-reweightedWitness p q w i=(q i/p i)*(p i-w i) := by
      dsimp only [reweightedWitness]
      field_simp [hp0] <;> ring
    _≤b*(p i-w i) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hpPos).mpr (hUpper i)) (sub_nonneg.mpr (hwp i))

theorem reweightedWitness_sum_lower {I : Type*} [Fintype I] (p q w : I → ℝ) (a : ℝ)
    (hp : ∀i,0≤p i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hLower : ∀i,a*p i≤q i) :
    a*(∑i,w i)≤∑i,reweightedWitness p q w i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => reweightedWitness_lower p q w a hp hw hwp hLower i

theorem reweightedWitness_fine_gap {I : Type*} [Fintype I] (p q w : I → ℝ) (b : ℝ)
    (hp : ∀i,0≤p i) (hq : ∀i,0≤q i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hUpper : ∀i,q i≤b*p i) (fine : Finset I) :
    (fine.sum (fun i => q i-reweightedWitness p q w i))≤b*(fine.sum (fun i => p i-w i)) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => reweightedWitness_gap_upper p q w b hp hq hw hwp hUpper i

theorem reweightedWitness_fine_power_bound {I : Type*} (p q w scale : I → ℝ) (b C s : ℝ)
    (hp : ∀i,0≤p i) (hw : ∀i,0≤w i) (hwp : ∀i,w i≤p i)
    (hb : 0≤b) (hUpper : ∀i,q i≤b*p i) (i : I) (hFine : w i≤C*(scale i)^s) :
    reweightedWitness p q w i≤(b*C)*(scale i)^s := by
  exact (reweightedWitness_upper p q w b hp hw hwp hUpper i).trans
    ((mul_le_mul_of_nonneg_left hFine hb).trans_eq (by ring))

end HarmonicMeasure.WitnessEntropy

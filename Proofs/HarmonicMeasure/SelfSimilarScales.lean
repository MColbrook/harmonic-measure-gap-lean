module

public import HarmonicMeasure.ShrinkingScales
public import HarmonicMeasure.SelfSimilarCoding

@[expose] public section


/-!
# Actual variable contraction products as shrinking scales

No comparison of word products with a single contraction factor is substituted
for the variable products. The positive lower adjacent ratio is constructed
from the finite family of actual positive dilation ratios.
-/
noncomputable section
open Filter Set Function
open scoped NNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {I X : Type*} [Fintype I] [MetricSpace X] [Nontrivial X]
variable (S : SimilaritySystem I X)

def lowerRatio : ℝ := 1/(1+∑ i : I, 1/(Dilation.ratio (S.maps i) : ℝ))

theorem lowerRatio_pos : 0 < S.lowerRatio := by
  have hnon : 0 ≤ ∑ i : I, 1/(Dilation.ratio (S.maps i) : ℝ) :=
    Finset.sum_nonneg fun i _ => (one_div_pos.mpr (by exact_mod_cast Dilation.ratio_pos (S.maps i))).le
  dsimp [lowerRatio]
  positivity

theorem lowerRatio_le (i : I) : S.lowerRatio ≤ (Dilation.ratio (S.maps i) : ℝ) := by
  have hp (j : I) : 0 < (Dilation.ratio (S.maps j) : ℝ) := by
    exact_mod_cast Dilation.ratio_pos (S.maps j)
  have hs : 0 ≤ ∑ j : I, 1/(Dilation.ratio (S.maps j) : ℝ) :=
    Finset.sum_nonneg fun j _ => (one_div_pos.mpr (hp j)).le
  have hi := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : I => 1/(Dilation.ratio (S.maps j) : ℝ))
    (fun j _ => (one_div_pos.mpr (hp j)).le) (Finset.mem_univ i)
  have hm := mul_le_mul_of_nonneg_right hi (hp i).le
  have hc : (1/(Dilation.ratio (S.maps i) : ℝ))*(Dilation.ratio (S.maps i) : ℝ)=1 :=
    div_mul_cancel₀ _ (hp i).ne'
  unfold lowerRatio
  apply (div_le_iff₀ (by linarith : 0 < 1+∑ j : I, 1/(Dilation.ratio (S.maps j) : ℝ))).mpr
  nlinarith [hp i]

def wordRadius (x : ℕ → I) (n : ℕ) : ℝ := (S.wordRatio (PiNat.res x n) : ℝ)

theorem wordRadius_zero (x : ℕ → I) : S.wordRadius x 0 = 1 := by
  simp [wordRadius,wordRatio]

theorem wordRadius_pos (x : ℕ → I) (n : ℕ) : 0 < S.wordRadius x n := by
  unfold wordRadius
  rw [← S.wordMap_ratio]
  exact_mod_cast Dilation.ratio_pos (S.wordMap (PiNat.res x n))

theorem wordRadius_succ (x : ℕ → I) (n : ℕ) :
    S.wordRadius x (n+1) = (Dilation.ratio (S.maps (x n)) : ℝ)*S.wordRadius x n := by
  simp [wordRadius,wordRatio,PiNat.res_succ]

theorem wordRadius_antitone (x : ℕ → I) : Antitone (S.wordRadius x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [S.wordRadius_succ]
  have hq : (Dilation.ratio (S.maps (x n)) : ℝ) ≤ 1 := by
    exact_mod_cast (S.contracting (x n)).le
  nlinarith [S.wordRadius_pos x n]

theorem wordRadius_tendsto_zero (x : ℕ → I) : Tendsto (S.wordRadius x) atTop (𝓝 0) := by
  have hq : (S.maxRatio : ℝ) < 1 := by exact_mod_cast S.maxRatio_lt_one
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hq)
  · intro n; exact (S.wordRadius_pos x n).le
  · intro n
    have hb := S.wordRatio_le_max_pow (PiNat.res x n)
    have hb' : S.wordRatio (PiNat.res x n) ≤ S.maxRatio^n := by simpa using hb
    exact_mod_cast hb'

theorem wordRadius_step_lower (x : ℕ → I) (n : ℕ) :
    S.lowerRatio*S.wordRadius x n ≤ S.wordRadius x (n+1) := by
  rw [S.wordRadius_succ]
  exact mul_le_mul_of_nonneg_right (S.lowerRatio_le (x n)) (S.wordRadius_pos x n).le

/-- The actual products satisfy every scale hypothesis by proved properties. -/
def geometricScales (x : ℕ → I) : HarmonicMeasure.GeometricScales where
  radius := S.wordRadius x
  pos := S.wordRadius_pos x
  antitone := S.wordRadius_antitone x
  tendsto_zero := S.wordRadius_tendsto_zero x
  lowerRatio := S.lowerRatio
  lower_pos := S.lowerRatio_pos
  step_lower := S.wordRadius_step_lower x

end HarmonicMeasure.SelfSimilar.SimilaritySystem

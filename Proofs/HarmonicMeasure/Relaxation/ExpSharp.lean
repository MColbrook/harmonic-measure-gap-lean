module

public import HarmonicMeasure.Relaxation.ExpCorrection
public import HarmonicMeasure.Relaxation.Tangent

@[expose] public section


noncomputable section
open Set MeasureTheory
set_option autoImplicit false

namespace HarmonicMeasure.Relaxation

/-- The paper's nonlinear exponential minorant in equation (6.3). -/
def exponentialMinorant (m : ℕ) (h : ℝ) : ℝ :=
  (1+expConstant)*h-expConstant+(2*expConstant/(m : ℝ))*positiveCorrection h

/-- Its supporting affine functions, used to integrate the convex estimate. -/
def exponentialAffine (m : ℕ) (ξ h : ℝ) : ℝ :=
  ((1+expConstant)+(2*expConstant/(m : ℝ))*supportSlope ξ)*h +
    (-expConstant+(2*expConstant/(m : ℝ))*(positiveCorrection ξ-supportSlope ξ*ξ))

theorem exponentialMinorant_lower {m : ℕ} (hm : 2 ≤ m) {h t : ℝ}
    (ht : EndpointAdmissible m h t) :
    exponentialMinorant m h ≤ endpoint m exponentialWeight h t := by
  exact exponential_strong_lower hm ht

theorem exponentialMinorant_continuous (m : ℕ) : Continuous (exponentialMinorant m) := by
  have hq := positiveCorrection_continuous
  unfold exponentialMinorant
  fun_prop

theorem exponentialMinorant_growth {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |exponentialMinorant m h| ≤ C*(1+|h|) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < expConstant := Real.exp_pos _
  have hd : 0 ≤ 2*expConstant/(m : ℝ) := by positivity
  obtain ⟨C, hC, hbound⟩ := affine_growth (1+expConstant) (-expConstant)
  refine ⟨C+2*expConstant/(m : ℝ), by positivity, ?_⟩
  intro h
  have hq := positiveCorrection_le_abs h
  have hmul := mul_le_mul_of_nonneg_left hq hd
  have hnon := mul_nonneg hd (positiveCorrection_nonnegative h)
  calc
    |exponentialMinorant m h| ≤ |(1+expConstant)*h-expConstant|+
        |(2*expConstant/(m : ℝ))*positiveCorrection h| := abs_add_le _ _
    _ ≤ C*(1+|h|)+(2*expConstant/(m : ℝ))*|h| := by
      rw [abs_of_nonneg hnon]
      exact add_le_add (by simpa only [sub_eq_add_neg] using hbound h) hmul
    _ ≤ (C+2*expConstant/(m : ℝ))*(1+|h|) := by nlinarith

theorem exponentialMinorant_isMinorant {m : ℕ} (hm : 2 ≤ m) :
    IsMinorant m exponentialWeight (exponentialMinorant m) := by
  apply minorant_of_lower hm exponentialWeight_isWeight (exponentialMinorant_continuous m)
    (exponentialMinorant_growth hm) (1+expConstant) (by unfold expConstant; positivity)
    (fun z hz => exponentialWeight_upper hz)
  exact fun _ _ ht => exponentialMinorant_lower hm ht

theorem exponentialMinorant_strictMono {m : ℕ} (hm : 2 ≤ m) :
    StrictMono (exponentialMinorant m) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < expConstant := Real.exp_pos _
  have hc : 0 < 1+expConstant := by positivity
  have hd : 0 ≤ 2*expConstant/(m : ℝ) := by positivity
  intro x y hxy
  have hlinear := mul_lt_mul_of_pos_left hxy hc
  have hcorrection := mul_le_mul_of_nonneg_left (positiveCorrection_monotone hxy.le) hd
  unfold exponentialMinorant
  linarith

theorem exponentialMinorant_convex {m : ℕ} (hm : 2 ≤ m) :
    ConvexOn ℝ univ (exponentialMinorant m) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < expConstant := Real.exp_pos _
  have hd : 0 ≤ 2*expConstant/(m : ℝ) := by positivity
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ α β hα hβ hsum
  change exponentialMinorant m (α*x+β*y) ≤ α*exponentialMinorant m x+β*exponentialMinorant m y
  have hq : positiveCorrection (α*x+β*y) ≤ α*positiveCorrection x+β*positiveCorrection y :=
    positiveCorrection_convex.2 (mem_univ x) (mem_univ y) hα hβ hsum
  have hmul := mul_le_mul_of_nonneg_left hq hd
  have heq : α*exponentialMinorant m x+β*exponentialMinorant m y =
      (1+expConstant)*(α*x+β*y)-expConstant +
        (2*expConstant/(m : ℝ))*(α*positiveCorrection x+β*positiveCorrection y) := by
    unfold exponentialMinorant
    calc
      _ = (1+expConstant)*(α*x+β*y)-(α+β)*expConstant+
          (2*expConstant/(m : ℝ))*(α*positiveCorrection x+β*positiveCorrection y) := by ring
      _ = _ := by rw [hsum]; ring
  rw [heq]
  unfold exponentialMinorant
  linarith

theorem exponentialAffine_lower {m : ℕ} (hm : 2 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ)
    {h t : ℝ} (ht : EndpointAdmissible m h t) :
    exponentialAffine m ξ h ≤ endpoint m exponentialWeight h t := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < expConstant := Real.exp_pos _
  have hd : 0 ≤ 2*expConstant/(m : ℝ) := by positivity
  have hsupport := mul_le_mul_of_nonneg_left (positiveCorrection_tangent hξ h) hd
  have hactual := exponentialMinorant_lower hm ht
  unfold exponentialAffine exponentialMinorant at *
  nlinarith

theorem exponentialAffine_isMinorant {m : ℕ} (hm : 2 ≤ m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    IsMinorant m exponentialWeight (exponentialAffine m ξ) := by
  unfold exponentialAffine
  apply minorant_of_lower hm exponentialWeight_isWeight (by fun_prop)
    (affine_growth _ _) (1+expConstant) (by unfold expConstant; positivity)
    (fun z hz => exponentialWeight_upper hz)
  intro h t ht
  exact exponentialAffine_lower hm hξ ht

/-- The source's scalar quadratic inequality follows for every actual feasible
law by integrating genuine affine supporting minorants. -/
theorem feasible_exponential_inequality {m : ℕ} (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ feasibleParameters m) :
    (1+expConstant)*(u/(1+u))-expConstant +
      (2*expConstant/(m : ℝ))*(u/(1+u))^2/(1+u/(1+u)) ≤ 0 := by
  obtain ⟨hu0, ν, hν, hfirst, hmean, hconstraints⟩ := hu
  letI : IsProbabilityMeasure ν := hν
  let ξ : ℝ := u/(1+u)
  have hξ : 0 ≤ ξ := div_nonneg hu0 (by positivity)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have ha : 0 < expConstant := Real.exp_pos _
  have hc : 0 < 1+expConstant := by positivity
  have hd : 0 ≤ 2*expConstant/(m : ℝ) := by positivity
  have hs : 0 ≤ supportSlope ξ := supportSlope_nonnegative hξ
  have hcoefficient : 0 ≤ (1+expConstant)+(2*expConstant/(m : ℝ))*supportSlope ξ := by positivity
  have hB := hconstraints exponentialWeight _ (exponentialAffine_isMinorant hm hξ)
  change (∫ h, ((1+expConstant)+(2*expConstant/(m : ℝ))*supportSlope ξ)*h +
    (-expConstant+(2*expConstant/(m : ℝ))*(positiveCorrection ξ-supportSlope ξ*ξ)) ∂ν) ≤ 0 at hB
  rw [integral_affine hfirst] at hB
  change ξ ≤ ∫ h : ℝ, h ∂ν at hmean
  have hmeancoef := mul_le_mul_of_nonneg_left hmean hcoefficient
  have hpoint : (1+expConstant)*ξ-expConstant+
      (2*expConstant/(m : ℝ))*positiveCorrection ξ ≤ 0 := by nlinarith
  change (1+expConstant)*ξ-expConstant+(2*expConstant/(m : ℝ))*ξ^2/(1+ξ) ≤ 0
  simpa only [positiveCorrection, max_eq_left hξ, mul_div_assoc] using hpoint

theorem feasible_le_root {m : ℕ} (hm : 2 ≤ m) {u : ℝ}
    (hu : u ∈ feasibleParameters m) :
    u ≤ positiveRoot (m : ℝ) expConstant/(1-positiveRoot (m : ℝ) expConstant) := by
  have hu0 : 0 ≤ u := hu.1
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 0 < expConstant := Real.exp_pos _
  have hratio0 : 0 ≤ u/(1+u) := by positivity
  have hroot := scalar_inequality_implies_root_bound hm0 ha hratio0
    (feasible_exponential_inequality hm hu)
  have hthreshold := positive_root_lt_threshold hm0 ha
  have hratio1 : expConstant/(1+expConstant) < 1 :=
    (div_lt_one (by positivity : 0 < 1+expConstant)).mpr (by linarith)
  have hroot1 : positiveRoot (m : ℝ) expConstant < 1 := hthreshold.trans hratio1
  have hcross := (div_le_iff₀ (by positivity : 0 < 1+u)).mp hroot
  apply (le_div_iff₀ (by linarith : 0 < 1-positiveRoot (m : ℝ) expConstant)).mpr
  nlinarith

/-- The finite-dimensional upper bound used in Theorem 6.3's proof, now for
the actual optimized relaxation and a fixed positive gap at each m. -/
theorem value_le_root {m : ℕ} (hm : 2 ≤ m) :
    value m ≤ positiveRoot (m : ℝ) expConstant/(1-positiveRoot (m : ℝ) expConstant) :=
  csSup_le (feasible_nonempty hm) (fun _ hu => feasible_le_root hm hu)

theorem root_ratio_lt_exp {m : ℕ} (hm : 2 ≤ m) :
    positiveRoot (m : ℝ) expConstant/(1-positiveRoot (m : ℝ) expConstant) < expConstant := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 0 < expConstant := Real.exp_pos _
  have hthreshold := positive_root_lt_threshold hm0 ha
  have hratio1 : expConstant/(1+expConstant) < 1 :=
    (div_lt_one (by positivity : 0 < 1+expConstant)).mpr (by linarith)
  have hroot1 := hthreshold.trans hratio1
  have hcross := (lt_div_iff₀ (by positivity : 0 < 1+expConstant)).mp hthreshold
  apply (div_lt_iff₀ (by linarith : 0 < 1-positiveRoot (m : ℝ) expConstant)).mpr
  nlinarith

theorem value_lt_exp {m : ℕ} (hm : 2 ≤ m) : value m < expConstant :=
  (value_le_root hm).trans_lt (root_ratio_lt_exp hm)


end HarmonicMeasure.Relaxation

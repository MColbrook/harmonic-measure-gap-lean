module

public import HarmonicMeasure.ScalarAssemble
public import HarmonicMeasure.ScalarNegative0
public import HarmonicMeasure.ScalarNegative1
public import HarmonicMeasure.ScalarNegative2
public import HarmonicMeasure.ScalarNegative3
public import HarmonicMeasure.ScalarNegative4
public import HarmonicMeasure.ScalarNegative5
public import HarmonicMeasure.ScalarNegative6
public import HarmonicMeasure.ScalarNegative7

@[expose] public section


/-! The exact full-domain cubic assertion of Lemma 6.1 and Appendix A. -/

noncomputable section
namespace HarmonicMeasure.Scalar

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem large_negative_margin (g p : ℝ)
    (hg : g ∈ Set.Icc (99 / 1000 : ℝ) 1) (hp : p ∈ Set.Icc (-2 : ℝ) 0) :
    (1 / 20000 : ℝ) ≤ poly (coeffA g) (coeffB g) (coeffC g) (coeffD g) p := by
  by_cases h0 : p ≤ (-7 / 4 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-2 : ℝ) (-7 / 4 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_0_left g hg) ?_ ?_ (negative_0_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_0_innerLeft g hg using 1 <;> norm_num
    · convert negative_0_innerRight g hg using 1 <;> norm_num
  by_cases h1 : p ≤ (-3 / 2 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-7 / 4 : ℝ) (-3 / 2 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_1_left g hg) ?_ ?_ (negative_1_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_1_innerLeft g hg using 1 <;> norm_num
    · convert negative_1_innerRight g hg using 1 <;> norm_num
  by_cases h2 : p ≤ (-5 / 4 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-3 / 2 : ℝ) (-5 / 4 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_2_left g hg) ?_ ?_ (negative_2_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_2_innerLeft g hg using 1 <;> norm_num
    · convert negative_2_innerRight g hg using 1 <;> norm_num
  by_cases h3 : p ≤ (-1 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-5 / 4 : ℝ) (-1 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_3_left g hg) ?_ ?_ (negative_3_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_3_innerLeft g hg using 1 <;> norm_num
    · convert negative_3_innerRight g hg using 1 <;> norm_num
  by_cases h4 : p ≤ (-3 / 4 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-1 : ℝ) (-3 / 4 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_4_left g hg) ?_ ?_ (negative_4_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_4_innerLeft g hg using 1 <;> norm_num
    · convert negative_4_innerRight g hg using 1 <;> norm_num
  by_cases h5 : p ≤ (-1 / 2 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-3 / 4 : ℝ) (-1 / 2 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_5_left g hg) ?_ ?_ (negative_5_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_5_innerLeft g hg using 1 <;> norm_num
    · convert negative_5_innerRight g hg using 1 <;> norm_num
  by_cases h6 : p ≤ (-1 / 4 : ℝ)
  · refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
      (-1 / 2 : ℝ) (-1 / 4 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
      (negative_6_left g hg) ?_ ?_ (negative_6_right g hg)
    · constructor <;> linarith [hp.1]
    · convert negative_6_innerLeft g hg using 1 <;> norm_num
    · convert negative_6_innerRight g hg using 1 <;> norm_num
  refine poly_bernstein_lower (coeffA g) (coeffB g) (coeffC g) (coeffD g)
    (-1 / 4 : ℝ) (0 : ℝ) (1 / 20000 : ℝ) p (by norm_num) ?_
    (negative_7_left g hg) ?_ ?_ (negative_7_right g hg)
  · constructor <;> linarith [hp.2]
  · convert negative_7_innerLeft g hg using 1 <;> norm_num
  · convert negative_7_innerRight g hg using 1 <;> norm_num

/-- Lemma 6.1, with its complete intended domain and one uniform positive
margin. The explicit witness is Delta = 1/20000. -/
theorem cubic_certificate : ∃ Δ : ℝ, 0 < Δ ∧
    ∀ t p : ℝ, t ∈ Set.Icc (0 : ℝ) 2 → -2 ≤ p →
      slope * (p - target * t) + Δ ≤ cubic t p := by
  exact cubic_certificate_from_strip large_negative_margin


end HarmonicMeasure.Scalar


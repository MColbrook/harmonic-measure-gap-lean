module

public import HarmonicMeasure.ScalarCore
public import LeanCert.Core.IntervalRat.Taylor
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace HarmonicMeasure.Scalar.Tangent128

def rowValue (K A B C D E g : ℝ) : ℝ :=
  K / g + A + B*g + C*g^2 + (D+E*g)*Real.log g

def tangentCubic (K A B C D E δ r L g : ℝ) : ℝ :=
  (K-D*r) + (A-δ+D*(L+1)-E*r)*g + (B+E*(L+1))*g^2 + C*g^3

theorem logarithmic_gap {r g L : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hL : L ≤ Real.log r) : 0 ≤ r + g*(Real.log g-L-1) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hg)
  rw [Real.log_div (ne_of_gt hr) (ne_of_gt hg)] at hlog
  have hmul : (L-Real.log g+1)*g ≤ r :=
    (le_div_iff₀ hg).mp (by linarith)
  nlinarith

theorem row_tangent_lower (K A B C D E δ r L g : ℝ)
    (hr : 0 < r) (hg : 0 < g) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hL : L ≤ Real.log r) :
    tangentCubic K A B C D E δ r L g ≤ g*(rowValue K A B C D E g-δ) := by
  have hgap := logarithmic_gap hr hg hL
  have hprod := mul_nonneg (add_nonneg hD (mul_nonneg hE hg.le)) hgap
  calc
    tangentCubic K A B C D E δ r L g ≤
      tangentCubic K A B C D E δ r L g + (D+E*g)*(r+g*(Real.log g-L-1)) := by
        linarith
    _ = g*(rowValue K A B C D E g-δ) := by
      unfold tangentCubic rowValue
      field_simp [ne_of_gt hg]
      <;> ring

theorem row_lower_of_tangent_nonneg (K A B C D E δ r L g : ℝ)
    (hr : 0 < r) (hg : 0 < g) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hL : L ≤ Real.log r) (hT : 0 ≤ tangentCubic K A B C D E δ r L g) :
    δ ≤ rowValue K A B C D E g := by
  have hQ := hT.trans (row_tangent_lower K A B C D E δ r L g hr hg hD hE hL)
  by_contra hn
  have hnegative : rowValue K A B C D E g-δ < 0 := by linarith
  exact (not_lt_of_ge hQ) (mul_neg_of_pos_of_neg hg hnegative)


end HarmonicMeasure.Scalar.Tangent128

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace HarmonicMeasure.Scalar.Fast128
open LeanCert.Core
structure Row where
 A : ℚ
 B : ℚ
 C : ℚ
 D : ℚ
 E : ℚ
 deriving Inhabited
structure Coefficients where
 a : ℚ
 b : ℚ
 c : ℚ
 d : ℚ

def rowArray : Array Row := #[
  { A := (329 / 250 : ℚ), B := (-99 / 500 : ℚ), C := (-1 / 1 : ℚ), D := (99 / 250 : ℚ), E := (2 / 1 : ℚ) },
  { A := (1867 / 1500 : ℚ), B := (-1589 / 6000 : ℚ), C := (-7 / 8 : ℚ), D := (759 / 2000 : ℚ), E := (11 / 6 : ℚ) },
  { A := (112739 / 96000 : ℚ), B := (-30439 / 96000 : ℚ), C := (-49 / 64 : ℚ), D := (363 / 1000 : ℚ), E := (161 / 96 : ℚ) },
  { A := (35363 / 32000 : ℚ), B := (-11351 / 32000 : ℚ), C := (-343 / 512 : ℚ), D := (693 / 2000 : ℚ), E := (49 / 32 : ℚ) },
  { A := (35363 / 32000 : ℚ), B := (-11351 / 32000 : ℚ), C := (-343 / 512 : ℚ), D := (693 / 2000 : ℚ), E := (49 / 32 : ℚ) },
  { A := (99439 / 96000 : ℚ), B := (-37667 / 96000 : ℚ), C := (-147 / 256 : ℚ), D := (33 / 100 : ℚ), E := (133 / 96 : ℚ) },
  { A := (11611 / 12000 : ℚ), B := (-997 / 2400 : ℚ), C := (-63 / 128 : ℚ), D := (627 / 2000 : ℚ), E := (5 / 4 : ℚ) },
  { A := (7203 / 8000 : ℚ), B := (-3391 / 8000 : ℚ), C := (-27 / 64 : ℚ), D := (297 / 1000 : ℚ), E := (9 / 8 : ℚ) },
  { A := (7203 / 8000 : ℚ), B := (-3391 / 8000 : ℚ), C := (-27 / 64 : ℚ), D := (297 / 1000 : ℚ), E := (9 / 8 : ℚ) },
  { A := (4999 / 6000 : ℚ), B := (-1297 / 3000 : ℚ), C := (-45 / 128 : ℚ), D := (561 / 2000 : ℚ), E := (1 / 1 : ℚ) },
  { A := (73631 / 96000 : ℚ), B := (-8183 / 19200 : ℚ), C := (-75 / 256 : ℚ), D := (33 / 125 : ℚ), E := (85 / 96 : ℚ) },
  { A := (22459 / 32000 : ℚ), B := (-519 / 1280 : ℚ), C := (-125 / 512 : ℚ), D := (99 / 400 : ℚ), E := (25 / 32 : ℚ) },
  { A := (22459 / 32000 : ℚ), B := (-519 / 1280 : ℚ), C := (-125 / 512 : ℚ), D := (99 / 400 : ℚ), E := (25 / 32 : ℚ) },
  { A := (61123 / 96000 : ℚ), B := (-7387 / 19200 : ℚ), C := (-25 / 128 : ℚ), D := (231 / 1000 : ℚ), E := (65 / 96 : ℚ) },
  { A := (6871 / 12000 : ℚ), B := (-4193 / 12000 : ℚ), C := (-5 / 32 : ℚ), D := (429 / 2000 : ℚ), E := (7 / 12 : ℚ) },
  { A := (1019 / 2000 : ℚ), B := (-599 / 2000 : ℚ), C := (-1 / 8 : ℚ), D := (99 / 500 : ℚ), E := (1 / 2 : ℚ) },
  { A := (1019 / 2000 : ℚ), B := (-599 / 2000 : ℚ), C := (-1 / 8 : ℚ), D := (99 / 500 : ℚ), E := (1 / 2 : ℚ) },
  { A := (5357 / 12000 : ℚ), B := (-599 / 2400 : ℚ), C := (-3 / 32 : ℚ), D := (363 / 2000 : ℚ), E := (5 / 12 : ℚ) },
  { A := (36899 / 96000 : ℚ), B := (-17767 / 96000 : ℚ), C := (-9 / 128 : ℚ), D := (33 / 200 : ℚ), E := (11 / 32 : ℚ) },
  { A := (10347 / 32000 : ℚ), B := (-3391 / 32000 : ℚ), C := (-27 / 512 : ℚ), D := (297 / 2000 : ℚ), E := (9 / 32 : ℚ) },
  { A := (10347 / 32000 : ℚ), B := (-3391 / 32000 : ℚ), C := (-27 / 512 : ℚ), D := (297 / 2000 : ℚ), E := (9 / 32 : ℚ) },
  { A := (25183 / 96000 : ℚ), B := (-2579 / 96000 : ℚ), C := (-9 / 256 : ℚ), D := (33 / 250 : ℚ), E := (7 / 32 : ℚ) },
  { A := (607 / 3000 : ℚ), B := (401 / 6000 : ℚ), C := (-3 / 128 : ℚ), D := (231 / 2000 : ℚ), E := (1 / 6 : ℚ) },
  { A := (1147 / 8000 : ℚ), B := (1401 / 8000 : ℚ), C := (-1 / 64 : ℚ), D := (99 / 1000 : ℚ), E := (1 / 8 : ℚ) },
  { A := (1147 / 8000 : ℚ), B := (1401 / 8000 : ℚ), C := (-1 / 64 : ℚ), D := (99 / 1000 : ℚ), E := (1 / 8 : ℚ) },
  { A := (1013 / 12000 : ℚ), B := (3401 / 12000 : ℚ), C := (-1 / 128 : ℚ), D := (33 / 400 : ℚ), E := (1 / 12 : ℚ) },
  { A := (2543 / 96000 : ℚ), B := (7801 / 19200 : ℚ), C := (-1 / 256 : ℚ), D := (33 / 500 : ℚ), E := (5 / 96 : ℚ) },
  { A := (-973 / 32000 : ℚ), B := (17401 / 32000 : ℚ), C := (-1 / 512 : ℚ), D := (99 / 2000 : ℚ), E := (1 / 32 : ℚ) },
  { A := (-973 / 32000 : ℚ), B := (17401 / 32000 : ℚ), C := (-1 / 512 : ℚ), D := (99 / 2000 : ℚ), E := (1 / 32 : ℚ) },
  { A := (-8381 / 96000 : ℚ), B := (65401 / 96000 : ℚ), C := (0 / 1 : ℚ), D := (33 / 1000 : ℚ), E := (1 / 96 : ℚ) },
  { A := (-859 / 6000 : ℚ), B := (5 / 6 : ℚ), C := (0 / 1 : ℚ), D := (33 / 2000 : ℚ), E := (0 / 1 : ℚ) },
  { A := (-99 / 500 : ℚ), B := (1 / 1 : ℚ), C := (0 / 1 : ℚ), D := (0 / 1 : ℚ), E := (0 / 1 : ℚ) }
]
def rowData (i : Fin 32) : Row := rowArray[i.val]!

def logArray : Array ℚ := #[
  (-2277703 / 1000000 : ℚ),
  (-2211297 / 1000000 : ℚ),
  (-537257 / 250000 : ℚ),
  (-2090409 / 1000000 : ℚ),
  (-2035037 / 1000000 : ℚ),
  (-495643 / 250000 : ℚ),
  (-966361 / 500000 : ℚ),
  (-1885239 / 1000000 : ℚ),
  (-183991 / 100000 : ℚ),
  (-898273 / 500000 : ℚ),
  (-350997 / 200000 : ℚ),
  (-857541 / 500000 : ℚ),
  (-1676711 / 1000000 : ℚ),
  (-819879 / 500000 : ℚ),
  (-802061 / 500000 : ℚ),
  (-98107 / 62500 : ℚ),
  (-1536447 / 1000000 : ℚ),
  (-1504253 / 1000000 : ℚ),
  (-1473063 / 1000000 : ℚ),
  (-1442817 / 1000000 : ℚ),
  (-706729 / 500000 : ℚ),
  (-1384937 / 1000000 : ℚ),
  (-1357207 / 1000000 : ℚ),
  (-665113 / 500000 : ℚ),
  (-1303953 / 1000000 : ℚ),
  (-1278353 / 1000000 : ℚ),
  (-78337 / 62500 : ℚ),
  (-614519 / 500000 : ℚ),
  (-75329 / 62500 : ℚ),
  (-591021 / 500000 : ℚ),
  (-1159347 / 1000000 : ℚ),
  (-284289 / 250000 : ℚ),
  (-557723 / 500000 : ℚ),
  (-547099 / 500000 : ℚ),
  (-67087 / 62500 : ℚ),
  (-1053009 / 1000000 : ℚ),
  (-206607 / 200000 : ℚ),
  (-1013451 / 1000000 : ℚ),
  (-994243 / 1000000 : ℚ),
  (-487699 / 500000 : ℚ),
  (-956901 / 1000000 : ℚ),
  (-46937 / 50000 : ℚ),
  (-460451 / 500000 : ℚ),
  (-451689 / 500000 : ℚ),
  (-177231 / 200000 : ℚ),
  (-108653 / 125000 : ℚ),
  (-34103 / 40000 : ℚ),
  (-418099 / 500000 : ℚ),
  (-410043 / 500000 : ℚ),
  (-804229 / 1000000 : ℚ),
  (-788619 / 1000000 : ℚ),
  (-773249 / 1000000 : ℚ),
  (-23691 / 31250 : ℚ),
  (-743201 / 1000000 : ℚ),
  (-728509 / 1000000 : ℚ),
  (-714029 / 1000000 : ℚ),
  (-174939 / 250000 : ℚ),
  (-171421 / 250000 : ℚ),
  (-10497 / 15625 : ℚ),
  (-658121 / 1000000 : ℚ),
  (-644619 / 1000000 : ℚ),
  (-631297 / 1000000 : ℚ),
  (-12363 / 20000 : ℚ),
  (-302587 / 500000 : ℚ),
  (-592363 / 1000000 : ℚ),
  (-115943 / 200000 : ℚ),
  (-22689 / 40000 : ℚ),
  (-554889 / 1000000 : ℚ),
  (-33919 / 62500 : ℚ),
  (-106133 / 200000 : ℚ),
  (-518769 / 1000000 : ℚ),
  (-507013 / 1000000 : ℚ),
  (-495393 / 1000000 : ℚ),
  (-120977 / 250000 : ℚ),
  (-59069 / 125000 : ℚ),
  (-115331 / 250000 : ℚ),
  (-450221 / 1000000 : ℚ),
  (-10981 / 25000 : ℚ),
  (-428377 / 1000000 : ℚ),
  (-13051 / 31250 : ℚ),
  (-407001 / 1000000 : ℚ),
  (-198241 / 500000 : ℚ),
  (-48259 / 125000 : ℚ),
  (-375769 / 1000000 : ℚ),
  (-91393 / 250000 : ℚ),
  (-355477 / 1000000 : ℚ),
  (-86371 / 250000 : ℚ),
  (-335589 / 1000000 : ℚ),
  (-325791 / 1000000 : ℚ),
  (-39511 / 125000 : ℚ),
  (-306479 / 1000000 : ℚ),
  (-296961 / 1000000 : ℚ),
  (-287533 / 1000000 : ℚ),
  (-17387 / 62500 : ℚ),
  (-134469 / 500000 : ℚ),
  (-25977 / 100000 : ℚ),
  (-62671 / 250000 : ℚ),
  (-3021 / 12500 : ℚ),
  (-232757 / 1000000 : ℚ),
  (-27989 / 125000 : ℚ),
  (-43029 / 200000 : ℚ),
  (-103227 / 500000 : ℚ),
  (-98919 / 500000 : ℚ),
  (-11831 / 62500 : ℚ),
  (-90413 / 500000 : ℚ),
  (-172427 / 1000000 : ℚ),
  (-82049 / 500000 : ℚ),
  (-77919 / 500000 : ℚ),
  (-29529 / 200000 : ℚ),
  (-436 / 3125 : ℚ),
  (-131459 / 1000000 : ℚ),
  (-123463 / 1000000 : ℚ),
  (-115531 / 1000000 : ℚ),
  (-107661 / 1000000 : ℚ),
  (-24963 / 250000 : ℚ),
  (-11513 / 125000 : ℚ),
  (-16883 / 200000 : ℚ),
  (-38393 / 500000 : ℚ),
  (-69213 / 1000000 : ℚ),
  (-30849 / 500000 : ℚ),
  (-54239 / 1000000 : ℚ),
  (-9367 / 200000 : ℚ),
  (-19743 / 500000 : ℚ),
  (-3219 / 100000 : ℚ),
  (-24947 / 1000000 : ℚ),
  (-4439 / 250000 : ℚ),
  (-1327 / 125000 : ℚ),
  (-3527 / 1000000 : ℚ)
]
def lowerLog (k : Fin 128) : ℚ := logArray[k.val]!
def gridA : ℚ := 99/1000
def gridB : ℚ := 1
def step : ℚ := (gridB-gridA)/128
def cellLo (k : ℕ) : ℚ := gridA+k*step
def cellHi (k : ℕ) : ℚ := gridA+(k+1)*step
def midpoint (k : Fin 128) : ℚ := (cellLo k.val+cellHi k.val)/2

def logLowerCheck (r L : ℚ) : Bool :=
 decide (0<r) && decide (L ≤ (IntervalRat.logComputable (IntervalRat.singleton r) 14).lo)

theorem logLowerCheck_correct {r L : ℚ} (h : logLowerCheck r L = true) :
 (L : ℝ) ≤ Real.log (r : ℝ) := by
 simp only [logLowerCheck, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨hr, hlow⟩ := h
 have hmem : (r : ℝ) ∈ IntervalRat.singleton r := by
   simp [IntervalRat.mem_def, IntervalRat.singleton]
 have hlog := IntervalRat.mem_logComputable hmem hr 14
 exact (show (L : ℝ) ≤ ((IntervalRat.logComputable (IntervalRat.singleton r) 14).lo : ℝ) by
   exact_mod_cast hlow).trans hlog.1

theorem row_signs : ∀ i : Fin 32, 0 ≤ (rowData i).D ∧ 0 ≤ (rowData i).E := by decide +kernel

theorem grid_geometry : ∀ k : Fin 128,
 cellLo k.val < cellHi k.val ∧ 0 < midpoint k := by decide +kernel

theorem logarithms_checked : ∀ k : Fin 128,
 logLowerCheck (midpoint k) (lowerLog k) = true := by decide +kernel


def constantK : ℚ := 32571/3312500
def margin : ℚ := 1/20000
def tangentCoefficients (i : Fin 32) (k : Fin 128) : Coefficients :=
 let row := rowData i
 let r := midpoint k
 let L := lowerLog k
 { a := constantK-row.D*r,
   b := row.A-margin+row.D*(L+1)-row.E*r,
   c := row.B+row.E*(L+1), d := row.C }
def qpoly (c : Coefficients) (x : ℚ) : ℚ := c.a+x*(c.b+x*(c.c+x*c.d))
def qderiv (c : Coefficients) (x : ℚ) : ℚ := c.b+x*(2*c.c+3*x*c.d)
def bernsteinCheck (i : Fin 32) (k : Fin 128) : Prop :=
 let c := tangentCoefficients i k
 let l := cellLo k.val
 let u := cellHi k.val
 0 ≤ qpoly c l ∧ 0 ≤ qpoly c l+(u-l)*qderiv c l/3 ∧
 0 ≤ qpoly c u-(u-l)*qderiv c u/3 ∧ 0 ≤ qpoly c u

instance bernsteinDecidable (i : Fin 32) (k : Fin 128) : Decidable (bernsteinCheck i k) := by
 unfold bernsteinCheck
 infer_instance

theorem bernstein_table_checked : ∀ i : Fin 32, ∀ k : Fin 128,
 bernsteinCheck i k := by decide +kernel

end HarmonicMeasure.Scalar.Fast128

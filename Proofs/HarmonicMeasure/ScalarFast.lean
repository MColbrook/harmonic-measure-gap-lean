module

public import HarmonicMeasure.ScalarFastTables
public import HarmonicMeasure.ScalarGrid

@[expose] public section

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace HarmonicMeasure.Scalar.Fast128
open HarmonicMeasure.Scalar

theorem real_cellLo (k : ℕ) :
 (cellLo k : ℝ) = (99/1000 : ℝ)+(1-99/1000)*(k : ℝ)/128 := by
 unfold cellLo step gridA gridB
 push_cast
 ring

theorem real_cellHi (k : ℕ) :
 (cellHi k : ℝ) = (99/1000 : ℝ)+(1-99/1000)*((k : ℝ)+1)/128 := by
 unfold cellHi step gridA gridB
 push_cast
 ring

theorem tangent_cast (i : Fin 32) (k : Fin 128) (g : ℝ) :
 poly ((tangentCoefficients i k).a : ℝ) ((tangentCoefficients i k).b : ℝ)
  ((tangentCoefficients i k).c : ℝ) ((tangentCoefficients i k).d : ℝ) g =
 Tangent128.tangentCubic (constantK : ℝ) ((rowData i).A : ℝ) ((rowData i).B : ℝ)
  ((rowData i).C : ℝ) ((rowData i).D : ℝ) ((rowData i).E : ℝ) (margin : ℝ)
  (midpoint k : ℝ) (lowerLog k : ℝ) g := by
 simp only [tangentCoefficients, Tangent128.tangentCubic, poly]
 push_cast
 ring

def rowValueReal (i : Fin 32) (g : ℝ) : ℝ :=
 Tangent128.rowValue (constantK : ℝ) ((rowData i).A : ℝ) ((rowData i).B : ℝ)
  ((rowData i).C : ℝ) ((rowData i).D : ℝ) ((rowData i).E : ℝ) g

theorem table_row_bound (i : Fin 32) :
 ∀ g ∈ Set.Icc (99/1000 : ℝ) 1, (margin : ℝ) ≤ rowValueReal i g := by
 intro g hg
 rcases uniform_grid_cover (99/1000) 1 g 128 (by norm_num) (by norm_num) hg with ⟨k,hk⟩
 have hk' : g ∈ Set.Icc (cellLo k.val : ℝ) (cellHi k.val : ℝ) := by
   simpa only [real_cellLo, real_cellHi, Nat.cast_ofNat] using hk
 have hb := bernstein_table_checked i k
 simp only [bernsteinCheck, qpoly, qderiv] at hb
 have hbern := rational_bernstein_lower (tangentCoefficients i k).a
   (tangentCoefficients i k).b (tangentCoefficients i k).c (tangentCoefficients i k).d
   (cellLo k.val) (cellHi k.val) 0 g (grid_geometry k).1 hk'
   hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
 rw [tangent_cast] at hbern
 simp only [Rat.cast_zero] at hbern
 have hr : 0 < (midpoint k : ℝ) := by exact_mod_cast (grid_geometry k).2
 have hg0 : 0 < g := by linarith [hg.1]
 have hD : 0 ≤ ((rowData i).D : ℝ) := by exact_mod_cast (row_signs i).1
 have hE : 0 ≤ ((rowData i).E : ℝ) := by exact_mod_cast (row_signs i).2
 have hL := logLowerCheck_correct (logarithms_checked k)
 exact Tangent128.row_lower_of_tangent_nonneg (constantK : ℝ)
  ((rowData i).A : ℝ) ((rowData i).B : ℝ) ((rowData i).C : ℝ)
  ((rowData i).D : ℝ) ((rowData i).E : ℝ) (margin : ℝ)
  (midpoint k : ℝ) (lowerLog k : ℝ) g hr hg0 hD hE hL hbern

theorem table_scaled_row_bound (i : Fin 32) :
 ∀ g ∈ Set.Icc (99/1000 : ℝ) 1,
 (0 : ℝ) ≤ (constantK : ℝ)+(((rowData i).A : ℝ)-(margin : ℝ))*g+
  ((rowData i).B : ℝ)*g^2+((rowData i).C : ℝ)*g^3+
  (((rowData i).D : ℝ)*g+((rowData i).E : ℝ)*g^2)*Real.log g := by
 intro g hg
 have hg0 : 0 < g := by linarith [hg.1]
 have h := mul_nonneg hg0.le (sub_nonneg.mpr (table_row_bound i g hg))
 have he : g*(rowValueReal i g-(margin : ℝ)) =
  (constantK : ℝ)+(((rowData i).A : ℝ)-(margin : ℝ))*g+
   ((rowData i).B : ℝ)*g^2+((rowData i).C : ℝ)*g^3+
   (((rowData i).D : ℝ)*g+((rowData i).E : ℝ)*g^2)*Real.log g := by
  unfold rowValueReal Tangent128.rowValue
  field_simp [ne_of_gt hg0]
  <;> ring
 rwa [he] at h

end HarmonicMeasure.Scalar.Fast128
module

public import AnnularHarmonicBound
public import Mathlib.Analysis.Calculus.FDeriv.Pi

@[expose] public section


/-! Supremum-coordinate estimates for the actual Frechet derivative,
needed to apply the actual compactness theorem to all second-order jets. -/
noncomputable section
open Filter Set PDE
open scoped Topology
namespace HarmonicMeasure.Annular

theorem native_operator_norm_le {d : ℕ} {κ : Type*} [Fintype κ]
    (T : Vec d →L[ℝ] (κ → ℝ)) (B : ℝ) (hB : 0≤B)
    (hT : ∀ i : Fin d,∀ k : κ,|(T (basisVec i)) k|≤B) :
    ‖T‖≤(d : ℝ)*B := by
  classical
  apply T.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hB)
  intro v
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (norm_nonneg v))).mpr
  intro k
  have hsum : (∑ i : Fin d,v i • basisVec i)=v := by
    ext j
    simp [basisVec,Pi.single_apply,mul_ite]
  have he : (T v) k=∑ i : Fin d,v i*(T (basisVec i)) k := by
    calc
      (T v) k=(T (∑ i : Fin d,v i • basisVec i)) k := by rw [hsum]
      _=_ := by simp
  rw [Real.norm_eq_abs,he]
  calc
    |∑ i : Fin d,v i*(T (basisVec i)) k|≤∑ i : Fin d,|v i*(T (basisVec i)) k| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤∑ _i : Fin d,‖v‖*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hi : |v i|≤‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
      exact mul_le_mul hi (hT i k) (abs_nonneg _) (norm_nonneg v)
    _=((d : ℝ)*B)*‖v‖ := by simp;ring

abbrev SecondJetIndex (d : ℕ) := Σ k : Fin 3, (Fin k.val → Fin d)

def coordinateSecondJet {d : ℕ} (v : Vec d → ℝ) (x : Vec d) : SecondJetIndex d → ℝ :=
  fun k => iteratedCoordDeriv k.1.val k.2 v x

theorem coordinateSecondJet_contDiffOn {d : ℕ} (v : Vec d → ℝ) (U : Set (Vec d))
    (hU : IsOpen U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateSecondJet v) U := by
  apply contDiffOn_pi.mpr
  intro k
  exact contDiffOn_iteratedCoordDeriv hU hv k.1.val k.2

theorem iteratedCoordDeriv_cons {d m : ℕ} (v : Vec d → ℝ) (ι : Fin m → Fin d)
    (j : Fin d) :
    iteratedCoordDeriv (m+1) (Fin.cases j ι) v=euclideanCoordDeriv j (iteratedCoordDeriv m ι v) := by
  simp only [iteratedCoordDeriv,Fin.cases_zero,Fin.cases_succ]

end HarmonicMeasure.Annular

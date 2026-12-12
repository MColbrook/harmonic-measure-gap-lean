module

public import CompactDensityPotential
public import HeatVacancyPDE

@[expose] public section


/-! The actual positive and negative volume charges of a compact smooth test.
They are genuine finite positive measures with proved finite Newtonian energy.
Their potential difference is proved pointwise equal to the original test
using the already checked normalized fundamental-solution identity.
The signed classical energy pairing is also proved from actual compact IBP. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff ENNReal Laplacian

namespace HarmonicMeasure.Potential

def testChargeDensity (d : ℕ) (φ : Euclidean d → ℝ) (x : Euclidean d) : ℝ :=
  -hessianTrace φ x

def testChargePositive (d : ℕ) (φ : Euclidean d → ℝ) (x : Euclidean d) : ℝ :=
  max (testChargeDensity d φ x) 0

def testChargeNegative (d : ℕ) (φ : Euclidean d → ℝ) (x : Euclidean d) : ℝ :=
  max (-testChargeDensity d φ x) 0

def positiveTestCharge (d : ℕ) (φ : Euclidean d → ℝ) : Measure (Euclidean d) :=
  compactDensityMeasure d (testChargePositive d φ)

def negativeTestCharge (d : ℕ) (φ : Euclidean d → ℝ) : Measure (Euclidean d) :=
  compactDensityMeasure d (testChargeNegative d φ)

theorem testChargeDensity_continuous (d : ℕ) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (testChargeDensity d φ) :=
  (smooth_hessianTrace_continuous d φ hφ).neg

theorem testChargeDensity_hasCompactSupport (d : ℕ) {φ : Euclidean d → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (testChargeDensity d φ) := by
  have hH : HasCompactSupport (rawHessian φ) :=
    (BMCompactCapacityV2.gradient_hasCompactSupport hc).fderiv (𝕜 := ℝ)
  exact hH.comp_left (g := fun A : Euclidean d →L[ℝ] Euclidean d =>
    -LinearMap.trace ℝ (Euclidean d) A.toLinearMap) (by simp)

theorem testChargePositive_continuous (d : ℕ) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (testChargePositive d φ) :=
  (testChargeDensity_continuous d hφ).max continuous_const

theorem testChargeNegative_continuous (d : ℕ) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (testChargeNegative d φ) :=
  (testChargeDensity_continuous d hφ).neg.max continuous_const

theorem testChargePositive_hasCompactSupport (d : ℕ) {φ : Euclidean d → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (testChargePositive d φ) :=
  (testChargeDensity_hasCompactSupport d hc).comp_left (g := fun r : ℝ => max r 0) (by simp)

theorem testChargeNegative_hasCompactSupport (d : ℕ) {φ : Euclidean d → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (testChargeNegative d φ) :=
  (testChargeDensity_hasCompactSupport d hc).comp_left (g := fun r : ℝ => max (-r) 0) (by simp)

theorem testCharge_parts_difference (d : ℕ) (φ : Euclidean d → ℝ) (x : Euclidean d) :
    testChargePositive d φ x - testChargeNegative d φ x = testChargeDensity d φ x := by
  unfold testChargePositive testChargeNegative
  by_cases h : 0 ≤ testChargeDensity d φ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    simp
  · have hn : testChargeDensity d φ x ≤ 0 := (lt_of_not_ge h).le
    rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
    ring

theorem isFinite_testCharges (d : ℕ) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    IsFiniteMeasure (positiveTestCharge d φ) ∧ IsFiniteMeasure (negativeTestCharge d φ) := by
  exact ⟨isFinite_compactDensityMeasure d (testChargePositive_continuous d hφ)
      (testChargePositive_hasCompactSupport d hc) (fun _ => le_max_right _ _),
    isFinite_compactDensityMeasure d (testChargeNegative_continuous d hφ)
      (testChargeNegative_hasCompactSupport d hc) (fun _ => le_max_right _ _)⟩

theorem testCharges_energy_ne_top (d : ℕ) (hd : 3 ≤ d) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    newtonianEnergy d (positiveTestCharge d φ) ≠ ⊤ ∧
      newtonianEnergy d (negativeTestCharge d φ) ≠ ⊤ := by
  exact ⟨newtonianEnergy_compactDensityMeasure_ne_top d hd
      (testChargePositive_continuous d hφ) (testChargePositive_hasCompactSupport d hc),
    newtonianEnergy_compactDensityMeasure_ne_top d hd
      (testChargeNegative_continuous d hφ) (testChargeNegative_hasCompactSupport d hc)⟩

theorem testCharge_potential_difference (d : ℕ) (hd : 3 ≤ d) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (x : Euclidean d) :
    (newtonianPotential d (positiveTestCharge d φ) x).toReal -
      (newtonianPotential d (negativeTestCharge d φ) x).toReal = φ x := by
  have hp := testChargePositive_continuous d hφ
  have hn := testChargeNegative_continuous d hφ
  have hpc := testChargePositive_hasCompactSupport d hc
  have hnc := testChargeNegative_hasCompactSupport d hc
  have hpi := integrable_newtonianFundamental_compact_density d hd hp hpc x
  have hni := integrable_newtonianFundamental_compact_density d hd hn hnc x
  change (newtonianPotential d (compactDensityMeasure d (testChargePositive d φ)) x).toReal -
    (newtonianPotential d (compactDensityMeasure d (testChargeNegative d φ)) x).toReal = φ x
  rw [newtonianPotential_compactDensityMeasure_toReal d hd hp hpc (fun _ => le_max_right _ _) x,
    newtonianPotential_compactDensityMeasure_toReal d hd hn hnc (fun _ => le_max_right _ _) x]
  calc
    _ = ∫ y, newtonianFundamental d (x - y) * testChargePositive d φ y -
        newtonianFundamental d (x - y) * testChargeNegative d φ y := (integral_sub hpi hni).symm
    _ = ∫ y, newtonianFundamental d (y - x) * (-Δ φ y) := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        change newtonianFundamental d (x - y) * testChargePositive d φ y -
          newtonianFundamental d (x - y) * testChargeNegative d φ y =
            newtonianFundamental d (y - x) * (-Δ φ y)
        rw [←mul_sub, testCharge_parts_difference, testChargeDensity,
          HarmonicMeasure.Heat.smooth_hessianTrace_eq_laplacian d hφ y,
          newtonianFundamental_sub_symm d x y]
    _ = φ x := integral_translated_newtonianFundamental_neg_laplacian d hd hφ hc x

theorem testCharge_energy_pairing (d : ℕ) {φ : Euclidean d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * testChargeDensity d φ x) = ∫ x, ‖gradient φ x‖ ^ 2 := by
  have hw : BMCompactPDE.HasWeakGradientOn univ φ (gradient φ) :=
    BMCompactPDE.hasWeakGradientOn_of_contDiffOn isOpen_univ hφ.contDiffOn
  have h := (integral_neg_laplacian_eq_weakGradient_pairing hw hφ hc).2.2
  simpa only [testChargeDensity,
    HarmonicMeasure.Heat.smooth_hessianTrace_eq_laplacian d hφ,
    real_inner_self_eq_norm_sq] using h


end HarmonicMeasure.Potential

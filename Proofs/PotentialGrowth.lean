module

public import NewtonianEquilibrium

@[expose] public section


/-!
Finite actual Newtonian energy gives finite potential almost everywhere and
uniform power-law ball bounds on measurable potential level sets.
The radius/exponent/coefficient statements are exact ENNReal inequalities.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HarmonicMeasure.Potential

theorem newtonianPotential_measurable (d : ℕ) (μ : Measure (Euclidean d)) [SFinite μ] :
    Measurable (newtonianPotential d μ) := by
  have hk : Measurable (fun z : Euclidean d × Euclidean d =>
      newtonianKernel d z.1 z.2) :=
    measurable_const.mul (rieszKernel_continuous (α := Euclidean d) (d - 2)).measurable
  exact hk.lintegral_prod_right

theorem newtonianPotential_finite_ae (d : ℕ) (μ : Measure (Euclidean d)) [SFinite μ]
    (hE : newtonianEnergy d μ ≠ ∞) :
    ∀ᵐ x ∂μ, newtonianPotential d μ x < ∞ := by
  apply ae_lt_top (newtonianPotential_measurable d μ)
  rw [← newtonianEnergy_eq_lintegral_potential]
  exact hE

theorem newtonian_ball_mass_le_potential (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [SFinite μ] (x : Euclidean d) (r : ℝ) (hr : 0 < r) :
    μ (Metric.ball x r) ≤ (newtonianPotential d μ x / newtonianCoefficient d) *
      (ENNReal.ofReal r) ^ (d - 2) := by
  let c := newtonianCoefficient d
  let R : ℝ≥0∞ := (ENNReal.ofReal r) ^ (d - 2)
  let a : ℝ≥0∞ := c * R⁻¹
  let b : ℝ≥0∞ := R * c⁻¹
  have hc0 : c ≠ 0 := (newtonianCoefficient_pos d).ne'
  have hcfin : c ≠ ∞ := newtonianCoefficient_ne_top d hd
  have hR0 : R ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne'
  have hRfin : R ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hba : b * a = 1 := by
    change (R * c⁻¹) * (c * R⁻¹) = 1
    calc
      (R * c⁻¹) * (c * R⁻¹) = (c⁻¹ * c) * (R * R⁻¹) := by ac_rfl
      _ = 1 := by rw [ENNReal.inv_mul_cancel hc0 hcfin,
        ENNReal.mul_inv_cancel hR0 hRfin, one_mul]
  have hk (y : Euclidean d) (hy : y ∈ Metric.ball x r) :
      a ≤ newtonianKernel d x y := by
    have hed : edist x y ≤ ENNReal.ofReal r := by
      rw [edist_dist]
      have hxy : dist x y < r := by simpa only [Metric.mem_ball, dist_comm] using hy
      exact ENNReal.ofReal_le_ofReal hxy.le
    change c * R⁻¹ ≤ c * (edist x y ^ (d - 2))⁻¹
    exact mul_le_mul' le_rfl
      (ENNReal.inv_le_inv.mpr (pow_le_pow_left' hed (d - 2)))
  have hpot : a * μ (Metric.ball x r) ≤ newtonianPotential d μ x := by
    calc
      a * μ (Metric.ball x r) = ∫⁻ _y in Metric.ball x r, a ∂μ := by simp
      _ ≤ ∫⁻ y in Metric.ball x r, newtonianKernel d x y ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        exact hk y hy
      _ ≤ newtonianPotential d μ x :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  calc
    μ (Metric.ball x r) = b * (a * μ (Metric.ball x r)) := by
      rw [← mul_assoc, hba, one_mul]
    _ ≤ b * newtonianPotential d μ x := mul_le_mul' le_rfl hpot
    _ = (newtonianPotential d μ x / newtonianCoefficient d) *
        (ENNReal.ofReal r) ^ (d - 2) := by
      dsimp only [b, R, c]
      rw [div_eq_mul_inv]
      ac_rfl

def potentialLevel (d : ℕ) (μ : Measure (Euclidean d)) (N : ℕ) : Set (Euclidean d) :=
  {x | newtonianPotential d μ x ≤ ((N + 1 : ℕ) : ℝ≥0∞)}

def potentialGrowthCoefficient (d N : ℕ) : ℝ≥0∞ :=
  ((N + 1 : ℕ) : ℝ≥0∞) / newtonianCoefficient d

theorem potentialLevel_measurable (d : ℕ) (μ : Measure (Euclidean d)) [SFinite μ] (N : ℕ) :
    MeasurableSet (potentialLevel d μ N) :=
  measurableSet_le (newtonianPotential_measurable d μ) measurable_const

theorem potentialGrowthCoefficient_ne_zero (d : ℕ) (hd : 3 ≤ d) (N : ℕ) :
    potentialGrowthCoefficient d N ≠ 0 := by
  unfold potentialGrowthCoefficient
  rw [div_eq_mul_inv]
  exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero N)
    (ENNReal.inv_ne_zero.mpr (newtonianCoefficient_ne_top d hd))

theorem potentialGrowthCoefficient_ne_top (d N : ℕ) :
    potentialGrowthCoefficient d N ≠ ∞ := by
  unfold potentialGrowthCoefficient
  exact ENNReal.mul_ne_top (by simp)
    (ENNReal.inv_ne_top.mpr (newtonianCoefficient_pos d).ne')

theorem potentialLevel_ball_growth (d : ℕ) (hd : 3 ≤ d)
    (μ : Measure (Euclidean d)) [SFinite μ] (N : ℕ)
    (x : Euclidean d) (hx : x ∈ potentialLevel d μ N) (r : ℝ) (hr : 0 < r) :
    μ (Metric.ball x r) ≤ potentialGrowthCoefficient d N *
      (ENNReal.ofReal r) ^ ((d - 2 : ℕ) : ℝ) := by
  have hball := newtonian_ball_mass_le_potential d hd μ x r hr
  have hdiv : newtonianPotential d μ x / newtonianCoefficient d ≤
      ((N + 1 : ℕ) : ℝ≥0∞) / newtonianCoefficient d :=
    mul_le_mul' hx le_rfl
  simpa only [potentialGrowthCoefficient, ENNReal.rpow_natCast] using
    hball.trans (mul_le_mul' hdiv le_rfl)

theorem potentialLevels_full_measure (d : ℕ) (μ : Measure (Euclidean d)) [SFinite μ]
    (hE : newtonianEnergy d μ ≠ ∞) :
    μ (⋃ N : ℕ, potentialLevel d μ N)ᶜ = 0 := by
  apply ae_iff.mp
  filter_upwards [newtonianPotential_finite_ae d μ hE] with x hx
  have hx' : newtonianPotential d μ x < ⨆ N : ℕ, (N : ℝ≥0∞) := by
    rw [ENNReal.iSup_natCast]
    exact hx
  obtain ⟨N, hN⟩ := lt_iSup_iff.mp hx'
  refine mem_iUnion.mpr ⟨N, ?_⟩
  change newtonianPotential d μ x ≤ ((N + 1 : ℕ) : ℝ≥0∞)
  exact hN.le.trans (by exact_mod_cast Nat.le_succ N)

end HarmonicMeasure.Potential



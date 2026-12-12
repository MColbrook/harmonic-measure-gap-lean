module

public import HeatOperator
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section


/-! Actual standard Gaussian measure and exact positive-integral rescaling.
The spatial scaling proof adapts this project's reviewed HeatScaling.lean;
all measure changes use Mathlib's kernel-checked Haar map theorem. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat

theorem kernel_time_space_scale (d : ℕ) {a t : ℝ} (ha : 0<a) (ht : 0<t) (z : Ambient d) :
    kernel d (a^2*t) (a • z)=(a^d)⁻¹*kernel d t z := by
  have hp : (a^2)^(-(d : ℝ)/2)=(a^d)⁻¹ := by
    rw [←Real.rpow_natCast_mul ha.le 2 (-(d : ℝ)/2)]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ)*(-(d : ℝ)/2)= -(d : ℝ) by ring,Real.rpow_neg ha.le,Real.rpow_natCast]
  have he : -‖a • z‖^2/(4*(a^2*t))= -‖z‖^2/(4*t) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
    field_simp
    <;>ring
  unfold kernel
  rw [show 4*Real.pi*(a^2*t)=(4*Real.pi*t)*(a^2) by ring,
    Real.mul_rpow (by positivity : 0≤4*Real.pi*t) (sq_nonneg a),hp,he]
  ring

theorem lintegral_comp_pos_smul (d : ℕ) {a : ℝ} (ha : 0<a)
    {F : Ambient d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z,F (a • z))=ENNReal.ofReal ((a^d)⁻¹)*(∫⁻ y,F y) := by
  rw [←lintegral_map hF (measurable_const_smul a),
    Measure.map_addHaar_smul (volume : Measure (Ambient d)) ha.ne',lintegral_smul_measure]
  have hn : Module.finrank ℝ (Ambient d)=d := by simp [Ambient]
  rw [hn,abs_of_pos (inv_pos.mpr (pow_pos ha d))]
  simp only [smul_eq_mul]

theorem lintegral_kernel_space_scale (d : ℕ) {a t : ℝ} (ha : 0<a) (ht : 0<t)
    {F : Ambient d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y,ENNReal.ofReal (kernel d (a^2*t) y)*F y)=
      ∫⁻ z,ENNReal.ofReal (kernel d t z)*F (a • z) := by
  have hm : Measurable (fun y => ENNReal.ofReal (kernel d (a^2*t) y)*F y) :=
    (kernel_contDiff d (a^2*t)).continuous.measurable.ennreal_ofReal.mul hF
  have hh := lintegral_comp_pos_smul d ha hm
  simp_rw [kernel_time_space_scale d ha ht,
    ENNReal.ofReal_mul (inv_pos.mpr (pow_pos ha d)).le,mul_assoc] at hh
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  exact ((ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos ha d))).ne'
    ENNReal.ofReal_ne_top).mp (by simpa only [mul_comm] using hh)).symm

def standardGaussian (d : ℕ) : Measure (Ambient d) :=
  volume.withDensity (fun z => ENNReal.ofReal (kernel d (1/2) z))

theorem kernel_half_eq_standard_density (d : ℕ) (z : Ambient d) :
    kernel d (1/2) z=(2*Real.pi)^(-(d : ℝ)/2)*Real.exp (-‖z‖^2/2) := by
  unfold kernel
  rw [show 4*Real.pi*(1/2)=2*Real.pi by ring,show (4 : ℝ)*(1/2)=2 by norm_num]

instance standardGaussian_isProbability (d : ℕ) : IsProbabilityMeasure (standardGaussian d) := by
  constructor
  unfold standardGaussian
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [←ofReal_integral_eq_lintegral_ofReal (kernel_integrable d (by norm_num : (0 : ℝ)<1/2))
    (ae_of_all _ (fun z => (kernel_pos d (by norm_num : (0 : ℝ)<1/2) z).le)),
    kernel_integral d (by norm_num : (0 : ℝ)<1/2)]
  norm_num

theorem lintegral_standardGaussian (d : ℕ) {F : Ambient d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z,F z ∂standardGaussian d)=∫⁻ z,ENNReal.ofReal (kernel d (1/2) z)*F z := by
  exact lintegral_withDensity_eq_lintegral_mul volume
    (kernel_contDiff d (1/2)).continuous.measurable.ennreal_ofReal hF

theorem lintegral_kernel_mark_rescale (d : ℕ) {ρ : ℝ} (hρ : 0<ρ)
    {F : Ambient d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ y,ENNReal.ofReal (kernel d (ρ^2) y)*F y)=
      ∫⁻ z,F ((Real.sqrt 2*ρ) • z) ∂standardGaussian d := by
  let a := Real.sqrt 2*ρ
  have ha : 0<a := by dsimp [a];positivity
  have ht : a^2*(1/2)=ρ^2 := by
    dsimp [a]
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)]
    ring
  rw [←ht,lintegral_kernel_space_scale d ha (by norm_num : (0 : ℝ)<1/2) hF]
  exact (lintegral_standardGaussian d (hF.comp (measurable_const_smul a))).symm

end HarmonicMeasure.Heat

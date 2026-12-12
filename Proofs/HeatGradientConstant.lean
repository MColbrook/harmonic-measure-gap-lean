module

public import HeatPointGradientCoefficient
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section


/-! Exact normalization of the gradient far-field constant. The sphere area is
Mathlib's literal unnormalised Haar-to-sphere surface measure, not a new scalar
surrogate. Its volume identity is Mathlib's kernel theorem. -/
noncomputable section
open Filter MeasureTheory Set Real Metric
open scoped Topology ENNReal
namespace HarmonicMeasure.Heat
open HarmonicMeasure.Reduction HarmonicMeasure.Potential

def newtonianSphereArea (d : ℕ) : ℝ :=
  (volume : Measure (Ambient d)).toSphere.real univ

theorem gradientGammaCoefficient_eq (d : ℕ) (hd : 3≤d) :
    (-((4*Real.pi)^(-(d : ℝ)/2))/2)*
      (((1 : ℝ)/4)^(-((d : ℝ)/2))*Real.Gamma ((d : ℝ)/2)) =
        -((d : ℝ)-2)*(newtonianCoefficient d).toReal := by
  let D : ℝ := (d : ℝ)/2
  have hD : 1<D := by
    dsimp [D]
    have h : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hG : Real.Gamma D=(D-1)*Real.Gamma (D-1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one (show D-1≠0 by linarith)
  have hprod : (4*Real.pi)^(-D)*((1 : ℝ)/4)^(-D)=Real.pi^(-D) := by
    rw [←Real.mul_rpow (by positivity) (by norm_num)]
    congr 1
    ring
  have hneg : -(d : ℝ)/2= -D := by dsimp [D];ring
  rw [hneg]
  change (-((4*Real.pi)^(-D))/2)*(((1 : ℝ)/4)^(-D)*Real.Gamma D)=_
  calc
    _ = -(Real.pi^(-D))*Real.Gamma D/2 := by rw [←hprod];ring
    _ = _ := by
      rw [hG,newtonianCoefficient_toReal_gamma d hd,Real.rpow_neg (le_of_lt Real.pi_pos)]
      have hp : Real.pi^D≠0 := ne_of_gt (Real.rpow_pos_of_pos Real.pi_pos _)
      change -(Real.pi^D)⁻¹*((D-1)*Real.Gamma (D-1))/2=
        -((d : ℝ)-2)*(Real.Gamma (D-1)/(4*Real.pi^D))
      field_simp [hp]
      dsimp [D]
      ring

theorem exponent_coefficient_eq_inv_sphereArea (d : ℕ) (hd : 3≤d) :
    ((d : ℝ)-2)*(newtonianCoefficient d).toReal=(newtonianSphereArea d)⁻¹ := by
  have hq : (d-2 : ℕ)≠0 := by omega
  have hd0 : d≠0 := by omega
  have hv : (volume (ball (0 : Ambient d) 1)).toReal≠0 := by
    exact ENNReal.toReal_ne_zero.mpr ⟨(unitBall_volume_pos d).ne',unitBall_volume_ne_top d⟩
  unfold newtonianSphereArea newtonianCoefficient
  rw [Measure.toSphere_real_apply_univ]
  simp only [ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    finrank_euclideanSpace_fin,Measure.real_def]
  have hcast : ((d-2 : ℕ) : ℝ)=(d : ℝ)-2 := by
    rw [Nat.cast_sub (by omega : 2≤d)]
    norm_num
  rw [hcast]
  field_simp [hv,show (d : ℝ)≠0 by exact_mod_cast hd0,
    show (d : ℝ)-2≠0 by rw [←hcast];exact_mod_cast hq]

theorem regularizedGradientScalar_limit_sphereArea (d : ℕ) (hd : 3≤d)
    {τ : ℝ} (hτ : 0≤τ) :
    Tendsto (fun r : ℝ => r^d*regularizedGradientScalar d τ r) atTop
      (𝓝 (-(newtonianSphereArea d)⁻¹)) := by
  have h := regularizedGradientScalar_limit d hd hτ
  rw [gradientGammaCoefficient_eq d hd,neg_mul,
    exponent_coefficient_eq_inv_sphereArea d hd] at h
  exact h

end HarmonicMeasure.Heat

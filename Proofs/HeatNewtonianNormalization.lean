module

public import EuclideanHeatKernel
public import NewtonianBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section


/-! Exact reconciliation of the heat/Gamma normalization with the paper's
c_d=1/((d-2)d volume(B_1)). Uses actual Euclidean Lebesgue volume. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology
namespace HarmonicMeasure.Heat

theorem newtonianCoefficient_toReal_gamma (d : ℕ) (hd : 3≤d) :
    (newtonianCoefficient d).toReal=Real.Gamma ((d : ℝ)/2-1)/(4*Real.pi^((d : ℝ)/2)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  let D : ℝ := (d : ℝ)/2
  have hD : 1<D := by
    dsimp [D]
    have hdc : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hG : Real.Gamma (D+1)=D*(D-1)*Real.Gamma (D-1) := by
    have hG0 : Real.Gamma D=(D-1)*Real.Gamma (D-1) := by
      simpa only [sub_add_cancel] using Real.Gamma_add_one (show D-1≠0 by linarith)
    rw [Real.Gamma_add_one (show D≠0 by linarith),hG0]
    ring
  have hsqrt : Real.sqrt Real.pi^d=Real.pi^D := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul Real.pi_pos.le]
    congr 1
    dsimp [D]
    ring
  have hV : (volume (Metric.ball (0 : Ambient d) 1)).toReal=
      Real.pi^D/Real.Gamma (D+1) := by
    rw [EuclideanSpace.volume_ball (Fin d)]
    simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
    rw [ENNReal.toReal_ofReal (by positivity),hsqrt]
  have hp : Real.pi^D≠0 := (Real.rpow_pos_of_pos Real.pi_pos D).ne'
  have hΓ : Real.Gamma (D-1)≠0 := (Real.Gamma_pos_of_pos (by linarith : 0<D-1)).ne'
  unfold newtonianCoefficient
  rw [ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_natCast,hV,hG,Nat.cast_sub (show 2≤d by omega)]
  change (((d : ℝ)-2)*(d : ℝ)*(Real.pi^D/(D*(D-1)*Real.Gamma (D-1))))⁻¹=
    Real.Gamma (D-1)/(4*Real.pi^D)
  have hd0 : (d : ℝ)≠0 := by
    have hh : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  have hd2 : (d : ℝ)-2≠0 := by
    have hh : (3 : ℝ)≤d := by exact_mod_cast hd
    linarith
  field_simp [hp,hΓ,hd0,hd2,show D≠0 by linarith,show D-1≠0 by linarith]
  dsimp [D]
  ring

end HarmonicMeasure.Heat

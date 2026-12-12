module

public import RayleighMaximum
public import ParaboloidContact

@[expose] public section


/-! The largest eigenvalue and opening of the actual Riesz Hessian. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

def largestHessianEigenvalue (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : ℝ :=
  largestRayleigh (rawHessian v x)

def paraboloidOpening (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : ℝ :=
  max 1 (max (largestHessianEigenvalue d v x) (energyWeight v x/2))

theorem rawHessian_isSymmetric (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) :
    (rawHessian v x).toLinearMap.IsSymmetric := by
  intro a b
  simpa only [ContinuousLinearMap.coe_coe,real_inner_comm] using
    (rawHessian_symmetric d v hv x a b).symm

theorem largestHessianEigenvalue_hasEigenvalue (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (x : Ambient d) :
    Module.End.HasEigenvalue (rawHessian v x).toLinearMap (largestHessianEigenvalue d v x) := by
  letI : NeZero d := ⟨by omega⟩
  exact largestRayleigh_hasEigenvalue _ (rawHessian_isSymmetric d v hv x)

theorem largestHessianEigenvalue_le_iff (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (x : Ambient d) (a : ℝ) :
    largestHessianEigenvalue d v x≤a ↔ ∀ z : Ambient d,inner ℝ z (rawHessian v x z)≤a*‖z‖^2 := by
  letI : NeZero d := ⟨by omega⟩
  exact largestRayleigh_le_iff _ _

theorem largestHessianEigenvalue_continuous (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) : Continuous (largestHessianEigenvalue d v) := by
  letI : NeZero d := ⟨by omega⟩
  exact largestRayleigh_lipschitz.continuous.comp (smooth_rawHessian_continuous d v hv)

theorem paraboloidAdmissible_eigenvalue_iff (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (α : ℝ) (x : Ambient d) :
    x∈paraboloidAdmissible d v α ↔ largestHessianEigenvalue d v x≤α ∧ energyWeight v x/2≤α := by
  rw [largestHessianEigenvalue_le_iff d hd]
  change (_ ∧ energyWeight v x≤2*α) ↔ (_ ∧ energyWeight v x/2≤α)
  constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨h,by linarith⟩

theorem paraboloidOpening_continuous (d : ℕ) (hd : 0<d)
    (v : Ambient d → ℝ) (hv : ContDiff ℝ ∞ v) (hpos : ∀ x,0<v x) :
    Continuous (paraboloidOpening d v) :=
  continuous_const.max ((largestHessianEigenvalue_continuous d hd v hv).max
    ((smooth_energyWeight_continuous d v hv hpos).div_const 2))

end HarmonicMeasure.Contact

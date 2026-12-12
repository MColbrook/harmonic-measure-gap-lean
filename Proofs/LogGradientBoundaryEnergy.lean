module

public import WeightedLogIdentity
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section


/-! A cutoff error bound independent of the heat scale. Its only profile
quantity is the actual global Dirichlet energy; compactness supplies a
single gradient bound for the fixed test function. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem exists_cutoff_gradient_bound (d : ℕ) (ψ : Ambient d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    ∃ B : ℝ,0≤B ∧ ∀ x,‖gradient ψ x‖≤B := by
  obtain ⟨B,hB⟩ := (gradient_hasCompactSupport d ψ hcψ).exists_bound_of_continuous
    (smooth_gradient d ψ hψ).continuous
  exact ⟨max B 0,le_max_right _ _,fun x => (hB x).trans (le_max_left _ _)⟩

theorem log_gradient_boundary_le_energy (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (B : ℝ) (hB0 : 0≤B) (hB : ∀ x,‖gradient ψ x‖≤B)
    (hg : Integrable (fun x => ‖gradient v x‖^2)) :
    |∫ x,Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)|≤
      (∫ x,‖gradient ψ x‖)+B*(∫ x,‖gradient v x‖^2) := by
  have hψgi : Integrable (fun x => ‖gradient ψ x‖) :=
    (smooth_gradient d ψ hψ).continuous.norm.integrable_of_hasCompactSupport
      (gradient_hasCompactSupport d ψ hcψ).norm
  have hb := (integral_regularized_log_boundary_tendsto d v ψ hv hψ hcψ).1
  have hmajor : Integrable (fun x => ‖gradient ψ x‖+B*‖gradient v x‖^2) := hψgi.add (hg.const_mul B)
  calc
    _≤∫ x,|Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)| := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm
        (fun x => Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)))
    _≤∫ x,‖gradient ψ x‖+B*‖gradient v x‖^2 := by
      apply integral_mono hb.abs hmajor
      intro x
      exact (log_inner_global_bound (gradient v x) (gradient ψ x)).trans (by
        have hprod := mul_le_mul_of_nonneg_left (hB x) (sq_nonneg ‖gradient v x‖)
        nlinarith)
    _=(∫ x,‖gradient ψ x‖)+B*(∫ x,‖gradient v x‖^2) := by
      rw [integral_add hψgi (hg.const_mul B),integral_const_mul]

theorem weighted_log_gradient_energy_remainder (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ x,0<hessianTrace v x)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x)
    (B : ℝ) (hB0 : 0≤B) (hB : ∀ x,‖gradient ψ x‖≤B)
    (hg : Integrable (fun x => ‖gradient v x‖^2)) :
    |(∫ x,ψ x*normalSecond (rawHessian v x) (gradient v x))+
      (∫ x,ψ x*(Real.log ‖gradient v x‖*hessianTrace v x))|≤
      (∫ x,‖gradient ψ x‖)+B*(∫ x,‖gradient v x‖^2) := by
  have hi := (weighted_log_gradient_identity d v ψ hv htrace hψ hcψ hψn).2
  have he : (∫ x,ψ x*normalSecond (rawHessian v x) (gradient v x))+
      (∫ x,ψ x*(Real.log ‖gradient v x‖*hessianTrace v x))=
      -(∫ x,Real.log ‖gradient v x‖*inner ℝ (gradient v x) (gradient ψ x)) := by linarith
  rw [he,abs_neg]
  exact log_gradient_boundary_le_energy d v ψ hv hψ hcψ B hB0 hB hg

end HarmonicMeasure.Contact

module

public import AnnularLocalIntegral
public import BadHessianDomain

@[expose] public section


/-! Exact physical rescaling of the literal bad set. Hessian and W have
the same positive scaling factor, so C is unchanged and the actual
Lebesgue integral has precisely the coded-cylinder mass factor. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace Pointwise
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem annularRescale_badHessian_at (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (c y : Ambient d) (R α C : ℝ) (hR : 0<R) (hα : 0<α) :
    C*energyWeight (annularRescale d u c R α) (c+R • y)<
      ‖rawHessian (annularRescale d u c R α) (c+R • y)‖ ↔
        C*energyWeight u y<‖rawHessian u y‖ := by
  have he : R⁻¹ • (c+R • y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  rw [annularRescale_energyWeight_at d u c _ R α hR hα
    (hu.differentiable (by norm_num) _),annularRescale_rawHessian_at d u c _ R α hu.contDiffAt,
    he,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hα (sq_pos_of_pos hR))]
  simpa only [mul_assoc,mul_left_comm] using
    (mul_lt_mul_iff_right₀ (div_pos hα (sq_pos_of_pos hR)) :
      (α/R^2)*(C*energyWeight u y)<(α/R^2)*‖rawHessian u y‖ ↔ C*energyWeight u y<‖rawHessian u y‖)

theorem annularRescale_badHessian_domain (d : ℕ) (u : Ambient d → ℝ)
    (hu : ContDiff ℝ 2 u) (K : Set (Ambient d)) (c : Ambient d)
    (R α C : ℝ) (hR : 0<R) (hα : 0<α) :
    (fun y => c+R • y) '' (K∩{y : Ambient d | C*energyWeight u y<‖rawHessian u y‖})=
      ((fun y => c+R • y) '' K)∩{x : Ambient d |
        C*energyWeight (annularRescale d u c R α) x<‖rawHessian (annularRescale d u c R α) x‖} := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hBad⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(annularRescale_badHessian_at d u hu c y R α C hR hα).mpr hBad⟩
  · rintro ⟨⟨y,hy,rfl⟩,hBad⟩
    exact ⟨y,⟨hy,(annularRescale_badHessian_at d u hu c y R α C hR hα).mp hBad⟩,rfl⟩

theorem annularRescale_badHessian_mass_factor (d : ℕ) (hd : 2≤d)
    (u : Ambient d → ℝ) (hu : ContDiff ℝ 2 u) (K : Set (Ambient d)) (hK : MeasurableSet K)
    (c : Ambient d) (R p C : ℝ) (hR : 0<R) (hp : 0<p)
    (hi : IntegrableOn (fun y => ‖rawHessian u y‖+energyWeight u y)
      (K∩{y : Ambient d | C*energyWeight u y<‖rawHessian u y‖})) :
    let v := annularRescale d u c R (p/R^(d-2))
    let A := ((fun y => c+R • y) '' K)∩{x : Ambient d | C*energyWeight v x<‖rawHessian v x‖}
    IntegrableOn (fun x => ‖rawHessian v x‖+energyWeight v x) A ∧
      (∫ x in A,‖rawHessian v x‖+energyWeight v x)=
        p*(∫ y in K∩{y : Ambient d | C*energyWeight u y<‖rawHessian u y‖},
          ‖rawHessian u y‖+energyWeight u y) := by
  dsimp only
  rw [←annularRescale_badHessian_domain d u hu K c R (p/R^(d-2)) C hR (div_pos hp (pow_pos hR _))]
  have hD : MeasurableSet (K∩{y : Ambient d | C*energyWeight u y<‖rawHessian u y‖}) :=
    hK.inter (measurableSet_badHessian d u hu.continuous.measurable C)
  exact ⟨annularRescale_hessian_energy_integrableOn d u hu c R (p/R^(d-2)) hR
    (div_pos hp (pow_pos hR _)) _ hD hi,annularRescale_mass_factor d hd u hu c R p hR hp _⟩

end HarmonicMeasure.Contact

module

public import UniformTangentBall
public import CodedHeatNormalization

@[expose] public section


/-! Actual inward tangent balls and their normalized radii under the exact
annular rescaling. Reuses the proved affine gradient formula and the proved
positive-scalar unit-gradient identity, retaining actual contactRadii sets. -/
noncomputable section
open Filter Set MeasureTheory Metric
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem annularRescale_at_forward_point (d : ℕ) (u : Ambient d→ℝ)
    (c y : Ambient d) (R α : ℝ) (hR : 0<R) :
    annularRescale d u c R α (c+R•y)=α*u y := by
  unfold annularRescale
  rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]

theorem annularRescale_contact_radius (d : ℕ) (u : Ambient d→ℝ)
    (hu : ContDiff ℝ 2 u) (c y : Ambient d) (R α κ : ℝ)
    (hR : 0<R) (hα : 0<α) (hκ : κ∈contactRadii d u y) :
    R*κ∈contactRadii d (annularRescale d u c R α) (c+R•y) := by
  let v := annularRescale d u c R α
  have hpre : R⁻¹•(c+R•y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  have hG : gradient v (c+R•y)=(α/R)•gradient u y := by
    rw [annularRescale_gradient d u hu,hpre]
  have hn : unitGradient (gradient v (c+R•y))=unitGradient (gradient u y) := by
    rw [hG]
    exact HarmonicMeasure.Heat.unitGradient_positive_smul d _ (div_pos hα hR)
  have hcenter : c+R•(y-κ•unitGradient (gradient u y))=
      (c+R•y)-(R*κ)•unitGradient (gradient v (c+R•y)) := by
    rw [hn]
    module
  have hdist (z1 z2 : Ambient d) : dist (c+R•z1) (c+R•z2)=R*dist z1 z2 := by
    rw [dist_eq_norm,show (c+R•z1)-(c+R•z2)=R•(z1-z2) by module,
      norm_smul,Real.norm_of_nonneg hR.le]
    rfl
  refine ⟨mul_pos hR hκ.1,
    point_in_tangent_ball d _ _ (unitGradient_norm_le_one _) _ (mul_pos hR hκ.1).le,?_⟩
  intro z hz
  let w := R⁻¹•(z-c)
  have hw : c+R•w=z := by
    dsimp [w]
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    abel
  have hz' := mem_closedBall.mp hz
  rw [←hcenter,←hw,hdist] at hz'
  have hwb : w∈closedBall (y-κ•unitGradient (gradient u y)) κ :=
    mem_closedBall.mpr ((mul_le_mul_iff_right₀ hR).mp hz')
  have hmax := hκ.2.2 hwb
  change v z≤v (c+R•y)
  change annularRescale d u c R α z≤annularRescale d u c R α (c+R•y)
  rw [←hw,annularRescale_at_forward_point d u c w R α hR,
    annularRescale_at_forward_point d u c y R α hR]
  exact mul_le_mul_of_nonneg_left hmax hα.le

theorem annularRescale_normalized_contact_radius (d : ℕ) (u : Ambient d→ℝ)
    (hu : ContDiff ℝ 2 u) (c y : Ambient d) (R α κ : ℝ)
    (hR : 0<R) (hα : 0<α) (hpos : 0<u y) :
    (R*κ)*‖gradient (annularRescale d u c R α) (c+R•y)‖/
      annularRescale d u c R α (c+R•y)=κ*‖gradient u y‖/u y := by
  have hpre : R⁻¹•(c+R•y-c)=y := by
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
  rw [annularRescale_gradient d u hu,hpre,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hα hR),annularRescale_at_forward_point d u c y R α hR]
  field_simp [hR.ne',hα.ne',hpos.ne'] <;> ring

theorem annularRescale_exists_physical_contact_endpoint (d : ℕ) (u : Ambient d→ℝ)
    (hu : ContDiff ℝ 2 u) (c y : Ambient d) (R α κ ε : ℝ)
    (hR : 0<R) (hR1 : R≤1) (hα : 0<α) (hpos : 0<u y)
    (hκ : κ∈contactRadii d u y) (hκ1 : κ≤1)
    (hε : ε≤κ*‖gradient u y‖/u y) :
    ∃ r∈contactRadii d (annularRescale d u c R α) (c+R•y),r≤1 ∧
      ε≤r*‖gradient (annularRescale d u c R α) (c+R•y)‖/
        annularRescale d u c R α (c+R•y) := by
  refine ⟨R*κ,annularRescale_contact_radius d u hu c y R α κ hR hα hκ,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hκ1 hR.le).trans (by simpa only [mul_one] using hR1)
  · rwa [annularRescale_normalized_contact_radius d u hu c y R α κ hR hα hpos]

end HarmonicMeasure.Contact

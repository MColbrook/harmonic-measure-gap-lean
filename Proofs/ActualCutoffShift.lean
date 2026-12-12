module

public import ActualCoefficientBounds
public import ActualCenteredRadialBudget

@[expose] public section


/-! The literal contact-center cutoff error. Its signed integral identity,
compact transition support and pointwise bound are proved before spatial
integration. The exterior C2 bounds remain natural explicit inputs. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def actualCutoffShiftError (m : ℕ) (v ψ : Ambient (m+1) → ℝ) (G : ℝ → ℝ) (ε : ℝ)
    (x : Ambient (m+1)) : ℝ :=
  energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
    (ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x))*actualRadialIntegrand m v G ε x z)

theorem actualCutoffShiftError_eq_difference (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hpos : ∀ x,0<v x) (hψ : Continuous ψ) {G : ℝ → ℝ} (hG : Relaxation.IsWeight G)
    {ε : ℝ} (hε : 0<ε) (x : Ambient (m+1)) :
    actualCutoffShiftError m v ψ G ε x=
      ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,actualRadialIntegrand m v G ε x z)-
      energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,centeredRadialIntegrand m v ψ G ε x z) := by
  have hX := normalizedContactEndpoint_nonnegative m v hpos x
  have hI := actualRadialIntegrand_intervalIntegrable m v x hG hε hX
  have hIC := centeredRadialIntegrand_intervalIntegrable m v ψ hψ x hG hε hX
  have heq : (fun z => (ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x))*actualRadialIntegrand m v G ε x z)=
      (fun z => ψ x*actualRadialIntegrand m v G ε x z-centeredRadialIntegrand m v ψ G ε x z) := by
    funext z
    unfold centeredRadialIntegrand
    ring
  unfold actualCutoffShiftError
  rw [heq,intervalIntegral.integral_sub (hI.const_mul _) hIC,intervalIntegral.integral_const_mul]
  ring

theorem contact_center_radial_mem_unitBall (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) {z : ℝ}
    (hz : z∈Icc (0 : ℝ) (normalizedContactEndpoint m v x)) :
    0≤z/radialScale m v x ∧ z/radialScale m v x≤1 := by
  have hc := radialScale_pos m v x hpos hg
  have hX : normalizedContactEndpoint m v x≤radialScale m v x := by
    calc
      _≤normalizedRadius m v (physicalContactEndpoint (m+1) v x) x := min_le_right _ _
      _=physicalContactEndpoint (m+1) v x*radialScale m v x := normalizedRadius_eq_mul_radialScale m v x hpos _
      _≤1*radialScale m v x := mul_le_mul_of_nonneg_right (physicalContactEndpoint_le_one _ _ _) hc.le
      _=radialScale m v x := one_mul _
  exact ⟨div_nonneg hz.1 hc.le,(div_le_one hc).mpr (hz.2.trans hX)⟩

theorem actualCutoffShiftError_zero_outside_transition (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hpos : ∀ x,0<v x) (hψ : ContDiff ℝ 1 ψ) (x : Ambient (m+1))
    (hx : x∉cutoffTransitionRegion (m+1) ψ) (G : ℝ → ℝ) (ε : ℝ) :
    actualCutoffShiftError m v ψ G ε x=0 := by
  by_cases hg : gradient v x=0
  · simp [actualCutoffShiftError,energyWeight,pointWeight,hg]
  · have hX := normalizedContactEndpoint_nonnegative m v hpos x
    have heq : (∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        (ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x))*actualRadialIntegrand m v G ε x z)=0 := by
      rw [intervalIntegral.integral_of_le hX]
      have hzEq : (fun z : ℝ => (ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x))*actualRadialIntegrand m v G ε x z)=ᵐ[
          volume.restrict (Ioc (0 : ℝ) (normalizedContactEndpoint m v x))] (fun _ => (0 : ℝ)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        obtain ⟨hr,hr1⟩ := contact_center_radial_mem_unitBall m v x (hpos x) hg ⟨hz.1.le,hz.2⟩
        rw [cutoff_shift_zero_outside_transition (m+1) v ψ hψ x hx hr hr1,sub_self,zero_mul]
      exact (integral_congr_ae hzEq).trans (by simp)
    simp [actualCutoffShiftError,heq]

theorem actualCutoffShiftError_pointwise_bound (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (hpos : ∀ x,0<v x) (x : Ambient (m+1)) (G : ℝ → ℝ) (ε : ℝ)
    (a M U C : ℝ) (ha : 0<a) (hM : 0≤M) (hU : 0≤U) (hC : 0≤C)
    (hva : a≤v x) (hg : ‖gradient v x‖≤M) (hψU : ∀ y,|ψ y|≤U)
    (hj : ∀ z∈Icc (0 : ℝ) 2,|actualRadialIntegrand m v G ε x z|≤C) :
    |actualCutoffShiftError m v ψ G ε x|≤(M^2/a)*((2*U*C)*2) := by
  have hX := normalizedContactEndpoint_nonnegative m v hpos x
  have hX2 : normalizedContactEndpoint m v x≤2 := min_le_left _ _
  have hW := energyWeight_upper_of_bounds (m+1) v x a M ha hM hva hg
  have hW0 : 0≤energyWeight v x := pointWeight_nonnegative (v x) (gradient v x) (hpos x)
  have hErr : |∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
      (ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x))*actualRadialIntegrand m v G ε x z|≤(2*U*C)*2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun z : ℝ => (ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x))*actualRadialIntegrand m v G ε x z)
      (a := (0 : ℝ)) (b := normalizedContactEndpoint m v x) (C := 2*U*C) (fun z hz => by
      rw [uIoc_of_le hX] at hz
      have hd : |ψ x-ψ (contactMap (m+1) v (z/radialScale m v x) x)|≤2*U :=
        (abs_sub _ _).trans (by linarith [hψU x,hψU (contactMap (m+1) v (z/radialScale m v x) x)])
      simpa only [Real.norm_eq_abs,abs_mul] using mul_le_mul hd (hj z ⟨hz.1.le,hz.2.trans hX2⟩)
        (abs_nonneg _) (by positivity : 0≤2*U))
    rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hX] at h
    exact h.trans (mul_le_mul_of_nonneg_left hX2 (by positivity))
  rw [actualCutoffShiftError,abs_mul,abs_of_nonneg hW0]
  exact mul_le_mul hW hErr (abs_nonneg _) (by positivity)

end HarmonicMeasure.Contact

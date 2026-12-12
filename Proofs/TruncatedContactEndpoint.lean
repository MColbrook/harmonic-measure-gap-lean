module

public import ActualRadialTailTruncation

@[expose] public section


/-! Actual endpoint slicing after z<=2 and the literal linear radial scale.
The zero-gradient case is kept explicit; infinite maximal contact radii
were clipped before conversion to real numbers in PhysicalContactEndpoint. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def radialScale (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) : ℝ :=
  ‖gradient v x‖/v x

def truncatedPhysicalEndpoint (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) : ℝ :=
  min (physicalContactEndpoint (m+1) v x) (2/radialScale m v x)

theorem radialScale_pos (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1))
    (hpos : 0<v x) (hg : gradient v x≠0) : 0<radialScale m v x :=
  div_pos (norm_pos_iff.mpr hg) hpos

theorem normalizedRadius_eq_mul_radialScale (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) (r : ℝ) :
    normalizedRadius m v r x=r*radialScale m v x := by
  by_cases hg : ‖gradient v x‖=0
  · simp [normalizedRadius,energyWeight,pointWeight,radialScale,hg]
  · unfold normalizedRadius energyWeight pointWeight radialScale
    field_simp [hg,hpos.ne']
    <;>ring

theorem scaled_min_two (R c : ℝ) (hc : 0≤c) : (min R (2/c))*c=min 2 (R*c) := by
  by_cases hc0 : c=0
  · simp [hc0]
  have hcp : 0<c := lt_of_le_of_ne hc (Ne.symm hc0)
  by_cases hR : R≤2/c
  · rw [min_eq_left hR,min_eq_right ((le_div_iff₀ hcp).mp hR)]
  · have hlt : 2/c<R := lt_of_not_ge hR
    have hprod : 2<R*c := (div_lt_iff₀ hcp).mp hlt
    rw [min_eq_right hlt.le,min_eq_left hprod.le,div_mul_cancel₀ _ hc0]

theorem normalized_truncatedPhysicalEndpoint (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) :
    normalizedRadius m v (truncatedPhysicalEndpoint m v x) x=normalizedContactEndpoint m v x := by
  simp only [normalizedRadius_eq_mul_radialScale m v x hpos,normalizedContactEndpoint,truncatedPhysicalEndpoint]
  exact scaled_min_two _ _ (div_nonneg (norm_nonneg _) hpos.le)

theorem truncatedPhysicalEndpoint_nonneg_le_one (m : ℕ) (v : Ambient (m+1) → ℝ)
    (x : Ambient (m+1)) (hpos : 0<v x) :
    0≤truncatedPhysicalEndpoint m v x ∧ truncatedPhysicalEndpoint m v x≤1 :=
  ⟨le_min (physicalContactEndpoint_nonneg (m+1) v x) (div_nonneg (by norm_num) (div_nonneg (norm_nonneg _) hpos.le)),
    (min_le_left _ _).trans (physicalContactEndpoint_le_one (m+1) v x)⟩

theorem truncatedPhysicalEndpoint_pos (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) :
    0<truncatedPhysicalEndpoint m v x :=
  lt_min (physicalContactEndpoint_pos (m+1) v hv x hg) (div_pos (by norm_num) (radialScale_pos m v x hpos hg))

theorem actual_truncated_contact_section_ae_eq (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (x : Ambient (m+1)) :
    {r : ℝ | (r,x)∈jointInteriorContactSet (m+1) v ∧ r≤1 ∧ normalizedRadius m v r x≤2}=ᵐ[volume]
      Ioc (0 : ℝ) (truncatedPhysicalEndpoint m v x) := by
  by_cases hg : gradient v x=0
  · have hA : {r : ℝ | (r,x)∈jointInteriorContactSet (m+1) v ∧ r≤1 ∧ normalizedRadius m v r x≤2}=∅ := by
      ext r
      simp [jointInteriorContactSet,interiorContactSet,hg]
    have hS : truncatedPhysicalEndpoint m v x=0 := by
      simp [truncatedPhysicalEndpoint,radialScale,hg,min_eq_right (physicalContactEndpoint_nonneg (m+1) v x)]
    simp [hA,hS]
  · have hc := radialScale_pos m v x (hpos x) hg
    filter_upwards [actual_contact_section_ae_eq (m+1) v hv x hg] with r hrA
    apply propext
    change ((r,x)∈jointInteriorContactSet (m+1) v ∧ r≤1)= (r∈Ioc (0 : ℝ) (physicalContactEndpoint (m+1) v x)) at hrA
    change ((r,x)∈jointInteriorContactSet (m+1) v ∧ r≤1 ∧ normalizedRadius m v r x≤2)↔
      (0<r ∧ r≤min (physicalContactEndpoint (m+1) v x) (2/radialScale m v x))
    rw [←and_assoc,hrA,normalizedRadius_eq_mul_radialScale m v x (hpos x) r]
    constructor
    · rintro ⟨hr,hz⟩
      exact ⟨hr.1,le_min hr.2 ((le_div_iff₀ hc).mpr hz)⟩
    · rintro ⟨hr,hR⟩
      exact ⟨⟨hr,hR.trans (min_le_left _ _)⟩,(le_div_iff₀ hc).mp (hR.trans (min_le_right _ _))⟩

def centeredRadialIntegrand (m : ℕ) (v ψ : Ambient (m+1) → ℝ) (G : ℝ → ℝ) (ε : ℝ)
    (x : Ambient (m+1)) (z : ℝ) : ℝ :=
  ψ (contactMap (m+1) v (z/radialScale m v x) x)*actualRadialIntegrand m v G ε x z

theorem actualContactRadialSource_scaled (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (G : ℝ → ℝ) (ε : ℝ) (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) (r : ℝ) :
    actualContactRadialSource m v ψ G ε (r,x)=
      energyWeight v x*radialScale m v x*centeredRadialIntegrand m v ψ G ε x (radialScale m v x*r) := by
  have hc : radialScale m v x≠0 := (radialScale_pos m v x hpos hg).ne'
  unfold actualContactRadialSource centeredRadialIntegrand
  rw [normalizedRadius_eq_mul_radialScale m v x hpos r]
  have hr : radialScale m v x*r/radialScale m v x=r := by field_simp [hc]
  rw [hr,mul_comm (radialScale m v x) r]
  change ψ (contactMap (m+1) v r x)*energyWeight v x*radialScale m v x*_=energyWeight v x*radialScale m v x*(ψ (contactMap (m+1) v r x)*_)
  ring

theorem actual_radial_source_linear_change (m : ℕ) (v ψ : Ambient (m+1) → ℝ)
    (G : ℝ → ℝ) (ε : ℝ) (x : Ambient (m+1)) (hpos : 0<v x) :
    (∫ r in (0 : ℝ)..truncatedPhysicalEndpoint m v x, actualContactRadialSource m v ψ G ε (r,x))=
      energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x, centeredRadialIntegrand m v ψ G ε x z) := by
  by_cases hg : gradient v x=0
  · have hW : energyWeight v x=0 := by simp [energyWeight,pointWeight,hg]
    simp [actualContactRadialSource,hW]
  · have hEq : (fun r : ℝ => actualContactRadialSource m v ψ G ε (r,x))=
        (fun r => energyWeight v x*radialScale m v x*centeredRadialIntegrand m v ψ G ε x (radialScale m v x*r)) :=
      funext (fun r => actualContactRadialSource_scaled m v ψ G ε x hpos hg r)
    rw [hEq,intervalIntegral.integral_const_mul]
    have hCV := intervalIntegral.smul_integral_comp_mul_left (centeredRadialIntegrand m v ψ G ε x) (radialScale m v x)
      (a := (0 : ℝ)) (b := truncatedPhysicalEndpoint m v x)
    have hEnd : radialScale m v x*truncatedPhysicalEndpoint m v x=normalizedContactEndpoint m v x := by
      rw [mul_comm]
      exact (normalizedRadius_eq_mul_radialScale m v x hpos _).symm.trans (normalized_truncatedPhysicalEndpoint m v x hpos)
    rw [smul_eq_mul,mul_zero,hEnd] at hCV
    rw [mul_assoc,hCV]

end HarmonicMeasure.Contact

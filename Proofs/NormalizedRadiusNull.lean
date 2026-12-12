module

public import ActualRightDerivativeBranch
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section


/-! Null exceptional sets are transported in actual contact coordinates.
For fixed noncritical x, z(r,x)=r W(x)/g(x) has a nonzero constant slope.
Only this linear preimage theorem is used; arbitrary smooth preimages of
null sets are not asserted to be null. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace HarmonicMeasure.Contact

def normalizedRadiusBadSet (m : ℕ) (v : Ambient (m+1) → ℝ) (N : Set ℝ) :
    Set (ℝ × Ambient (m+1)) :=
  {p | gradient v p.2≠0 ∧ normalizedRadius m v p.1 p.2∈N}

theorem normalizedRadiusBadSet_measurable (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (N : Set ℝ) (hN : MeasurableSet N) :
    MeasurableSet (normalizedRadiusBadSet m v N) := by
  have hg : Measurable (fun p : ℝ × Ambient (m+1) => gradient v p.2) :=
    (smooth_gradient (m+1) v hv).continuous.measurable.comp measurable_snd
  have hW : Measurable (fun p : ℝ × Ambient (m+1) => energyWeight v p.2) :=
    (smooth_energyWeight_continuous (m+1) v hv hpos).measurable.comp measurable_snd
  have hz : Measurable (fun p : ℝ × Ambient (m+1) => normalizedRadius m v p.1 p.2) :=
    (measurable_fst.mul hW).div hg.norm
  exact (hg (measurableSet_singleton (0 : Ambient (m+1)))).compl.inter (hz hN)

theorem normalizedRadiusBadSet_section_null (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hpos : ∀ x, 0<v x) (N : Set ℝ) (hN : (volume : Measure ℝ) N=0)
    (x : Ambient (m+1)) :
    (volume : Measure ℝ) ((fun r : ℝ => (r,x)) ⁻¹' normalizedRadiusBadSet m v N)=0 := by
  by_cases hg : gradient v x=0
  · have heq : ((fun r : ℝ => (r,x)) ⁻¹' normalizedRadiusBadSet m v N)=∅ := by
      ext r
      simp [normalizedRadiusBadSet,hg]
    rw [heq,measure_empty]
  · let c := energyWeight v x/‖gradient v x‖
    have hc : 0<c := div_pos (pointWeight_pos (v x) (gradient v x) (hpos x) (norm_pos_iff.mpr hg))
      (norm_pos_iff.mpr hg)
    have hZ (r : ℝ) : normalizedRadius m v r x=c*r := by dsimp [normalizedRadius,c];ring
    have heq : ((fun r : ℝ => (r,x)) ⁻¹' normalizedRadiusBadSet m v N)=
        ((fun r : ℝ => c*r) ⁻¹' N) := by
      ext r
      simp only [mem_preimage,normalizedRadiusBadSet,mem_setOf_eq,hg,ne_eq,not_false_eq_true,true_and,hZ]
    rw [heq]
    have h := Measure.addHaar_preimage_smul (μ := (volume : Measure ℝ)) hc.ne' N
    simpa only [smul_eq_mul,hN,mul_zero] using h

theorem normalizedRadiusBadSet_null (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (N : Set ℝ)
    (hNm : MeasurableSet N) (hN : (volume : Measure ℝ) N=0) :
    ((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))) (normalizedRadiusBadSet m v N)=0 := by
  rw [Measure.prod_apply_symm (normalizedRadiusBadSet_measurable m v hv hpos N hNm)]
  simp only [normalizedRadiusBadSet_section_null m v hpos N hN,lintegral_zero]

theorem normalizedRadiusBadSet_contact_image_null (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (N : Set ℝ)
    (hNm : MeasurableSet N) (hN : (volume : Measure ℝ) N=0) :
    ((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1))))
      (jointContactMap (m+1) v '' (normalizedRadiusBadSet m v N ∩ jointInteriorContactSet (m+1) v))=0 := by
  have hnull := measure_mono_null (Set.inter_subset_left :
    normalizedRadiusBadSet m v N ∩ jointInteriorContactSet (m+1) v⊆normalizedRadiusBadSet m v N)
    (normalizedRadiusBadSet_null m v hv hpos N hNm hN)
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := (volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))) ?_ hnull
  intro p hp
  exact (jointContactMap_differentiableAt (m+1) v hv p hp.1.1).differentiableWithinAt

theorem actual_normalizedRadius_avoids_null_ae (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0<v x) (htrace : ∀ z, 0<hessianTrace v z)
    (N : Set ℝ) (hNm : MeasurableSet N) (hN : (volume : Measure ℝ) N=0) :
    ∀ᵐ q : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      0<q.1 → ∃ p∈jointInteriorContactSet (m+1) v,
        jointContactMap (m+1) v p=q ∧ normalizedRadius m v p.1 p.2∉N := by
  have hAvoid : ∀ᵐ q : ℝ × Ambient (m+1) ∂((volume : Measure ℝ).prod (volume : Measure (Ambient (m+1)))),
      q∉jointContactMap (m+1) v '' (normalizedRadiusBadSet m v N ∩ jointInteriorContactSet (m+1) v) := by
    rw [ae_iff]
    simp only [not_not]
    convert! normalizedRadiusBadSet_contact_image_null m v hv hpos N hNm hN using 1
  filter_upwards [jointContactMap_image_ae (m+1) (by omega) v hv htrace,hAvoid] with q hq hno hqr
  obtain ⟨p,hp,hpq⟩ := hq.mpr hqr
  refine ⟨p,hp,hpq,?_⟩
  intro hz
  exact hno ⟨p,⟨⟨hp.2.1,hz⟩,hp⟩,hpq⟩

end HarmonicMeasure.Contact

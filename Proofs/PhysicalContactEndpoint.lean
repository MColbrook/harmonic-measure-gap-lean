module

public import ActualRadialCoordinates

@[expose] public section


/-! The genuine physical contact endpoint, clipped only by r<=1, and its
actual normalized endpoint. Finite endpoints and an infinite maximal
contact radius are both retained before the minimum is taken. -/
noncomputable section
open Set Filter MeasureTheory Matrix
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace HarmonicMeasure.Contact

def physicalContactEndpoint (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) : ℝ :=
  (min (maximalContactRadius d v x) 1).toReal

theorem physicalContactEndpoint_finite (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    min (maximalContactRadius d v x) 1≠(⊤ : ENNReal) :=
  (lt_of_le_of_lt (min_le_right _ _) (by simp : (1 : ENNReal)<⊤)).ne

theorem ofReal_physicalContactEndpoint (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    ENNReal.ofReal (physicalContactEndpoint d v x)=min (maximalContactRadius d v x) 1 :=
  ENNReal.ofReal_toReal (physicalContactEndpoint_finite d v x)

theorem physicalContactEndpoint_nonneg (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    0≤physicalContactEndpoint d v x := ENNReal.toReal_nonneg

theorem physicalContactEndpoint_le_one (d : ℕ) (v : Ambient d → ℝ) (x : Ambient d) :
    physicalContactEndpoint d v x≤1 := by
  have h := ENNReal.toReal_mono (by simp : (1 : ENNReal)≠⊤)
    (min_le_right (maximalContactRadius d v x) 1)
  simpa only [physicalContactEndpoint,ENNReal.toReal_one] using h

theorem physicalContactEndpoint_pos (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x≠0) :
    0<physicalContactEndpoint d v x := by
  obtain ⟨r,hr⟩ := contactRadii_nonempty d v hv x hg
  let a := min r 1
  have ha : 0<a := lt_min hr.1 zero_lt_one
  have hle : ENNReal.ofReal a≤min (maximalContactRadius d v x) 1 :=
    le_min ((ENNReal.ofReal_le_ofReal (min_le_left r 1)).trans (contactRadius_le_maximal d v x r hr))
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (min_le_right r 1))
  have h := ENNReal.toReal_mono (physicalContactEndpoint_finite d v x) hle
  rw [ENNReal.toReal_ofReal ha.le] at h
  exact ha.trans_le h

theorem physicalContactEndpoint_contact (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x≠0) :
    physicalContactEndpoint d v x∈contactRadii d v x := by
  apply contact_of_le_maximal d v hv x _ (physicalContactEndpoint_pos d v hv x hg)
  rw [ofReal_physicalContactEndpoint]
  exact min_le_left _ _

theorem physicalContactEndpoint_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) : Measurable (physicalContactEndpoint d v) := by
  have h : Measurable (fun x : Ambient d => min (maximalContactRadius d v x) (1 : ENNReal)) :=
    (maximalContactRadius_measurable d v hv).min (measurable_const : Measurable (fun _ : Ambient d => (1 : ENNReal)))
  exact h.ennreal_toReal

def normalizedContactEndpoint (m : ℕ) (v : Ambient (m+1) → ℝ) (x : Ambient (m+1)) : ℝ :=
  min 2 (normalizedRadius m v (physicalContactEndpoint (m+1) v x) x)

theorem normalizedContactEndpoint_pos_le_two (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) :
    0<normalizedContactEndpoint m v x ∧ normalizedContactEndpoint m v x≤2 :=
  ⟨lt_min (by norm_num) (normalizedRadius_pos m v x hpos hg _ (physicalContactEndpoint_pos (m+1) v hv x hg)),
    min_le_left _ _⟩

theorem actual_normalizedContactEndpoint_posSemidef (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0<hessianTrace v z)
    (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) :
    (1-normalizedContactEndpoint m v x • actualTangentMatrix m v x).PosSemidef := by
  let R := physicalContactEndpoint (m+1) v x
  let Z := normalizedRadius m v R x
  have hZ : 0<Z := normalizedRadius_pos m v x hpos hg R (physicalContactEndpoint_pos (m+1) v hv x hg)
  have hEnd : (1-Z • actualTangentMatrix m v x).PosSemidef :=
    actual_normalized_endpoint_posSemidef m v hv x hpos hg R
      (physicalContactEndpoint_contact (m+1) v hv x hg) htrace _ (selectedNormalFrame_zero m v x hg)
  have hX := normalizedContactEndpoint_pos_le_two m v hv x hpos hg
  by_cases heq : normalizedContactEndpoint m v x=Z
  · rw [heq]
    exact hEnd
  · exact (shifted_posDef_before_endpoint (actualTangentMatrix_isHermitian m v hv x) Z hZ hEnd
      (normalizedContactEndpoint m v x) ⟨hX.1.le,lt_of_le_of_ne (min_le_right 2 Z) heq⟩).posSemidef

theorem actual_normalizedContactEndpoint_admissible (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0<hessianTrace v z)
    (x : Ambient (m+1)) (hpos : 0<v x) (hg : gradient v x≠0) :
    Relaxation.EndpointAdmissible m (curvature v x) (normalizedContactEndpoint m v x) := by
  obtain ⟨hX,hX2⟩ := normalizedContactEndpoint_pos_le_two m v hv x hpos hg
  refine ⟨hX,hX2,?_⟩
  exact semidefinite_endpoint_trace (actualTangentMatrix_isHermitian m v hv x) (curvature v x)
    (normalizedContactEndpoint m v x) (actualTangentMatrix_trace m v hv x hpos hg)
    (actual_normalizedContactEndpoint_posSemidef m v hv htrace x hpos hg)

/-- The actual r-section is squeezed between Ioo(0,R) and Ioc(0,R).
The possible endpoint is retained and will be removed only as a null set. -/
theorem actual_contact_section_bounds (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x≠0) :
    Ioo (0 : ℝ) (physicalContactEndpoint d v x)⊆
      {r : ℝ | (r,x)∈jointInteriorContactSet d v ∧ r≤1} ∧
      {r : ℝ | (r,x)∈jointInteriorContactSet d v ∧ r≤1}⊆
        Ioc (0 : ℝ) (physicalContactEndpoint d v x) := by
  constructor
  · intro r hr
    have hlt : ENNReal.ofReal r<maximalContactRadius d v x :=
      (ofReal_strict_of_nonneg hr.1.le hr.2).trans_le (by
        rw [ofReal_physicalContactEndpoint];exact min_le_left _ _)
    refine ⟨⟨hr.1,?_⟩,hr.2.le.trans (physicalContactEndpoint_le_one d v x)⟩
    rw [interiorContactSet_eq d v r hr.1.le]
    exact ⟨hg,hlt⟩
  · intro r hr
    have hmax : ENNReal.ofReal r<maximalContactRadius d v x :=
      (Set.ext_iff.mp (interiorContactSet_eq d v r hr.1.1.le) x).mp hr.1.2 |>.2
    have hle : ENNReal.ofReal r≤min (maximalContactRadius d v x) 1 :=
      le_min hmax.le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.2)
    have hReal := ENNReal.toReal_mono (physicalContactEndpoint_finite d v x) hle
    rw [ENNReal.toReal_ofReal hr.1.1.le] at hReal
    exact ⟨hr.1.1,hReal⟩

theorem actual_contact_section_ae_eq (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (x : Ambient d) (hg : gradient v x≠0) :
    {r : ℝ | (r,x)∈jointInteriorContactSet d v ∧ r≤1}=ᵐ[volume]
      Ioc (0 : ℝ) (physicalContactEndpoint d v x) := by
  have hne : ∀ᵐ r : ℝ ∂volume, r≠physicalContactEndpoint d v x := by simp [ae_iff]
  filter_upwards [hne] with r hrne
  apply propext
  constructor
  · intro hp
    exact (actual_contact_section_bounds d v hv x hg).2 hp
  · intro hr
    exact (actual_contact_section_bounds d v hv x hg).1 ⟨hr.1,lt_of_le_of_ne hr.2 hrne⟩

end HarmonicMeasure.Contact

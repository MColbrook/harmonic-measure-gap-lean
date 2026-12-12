module

public import HarmonicMeasure.AffineSystems
public import Mathlib.Tactic

@[expose] public section


/-! Positive scaling of an actual compact separated similarity system.
The constructor is the literal conjugacy x ↦ r • S_i(r⁻¹ • x), with image
carrier. Reuses the proved affineDilation constructor and ratio theorem;
no contraction, disjointness or coding identity is assumed for the new system. -/
noncomputable section
open Set Function Metric
open scoped NNReal ENNReal Topology
namespace HarmonicMeasure.SelfSimilar.SimilaritySystem
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The actual positive scalar dilation, using the existing affine proof. -/
def positiveScaleDilation (r : ℝ) (hr : 0 < r) : X →ᵈ X :=
  Approximation.affineDilation 0 ⟨r, hr.le⟩ (by
    intro h
    exact hr.ne' (congrArg (fun t : NNReal => (t : ℝ)) h))

@[simp] theorem positiveScaleDilation_apply (r : ℝ) (hr : 0 < r) (x : X) :
    positiveScaleDilation r hr x=r • x := by
  change (0 : X)+r • x=r • x
  exact zero_add _

@[simp] theorem positiveScaleDilation_ratio [Nontrivial X] (r : ℝ) (hr : 0 < r) :
    Dilation.ratio (positiveScaleDilation (X := X) r hr)=⟨r, hr.le⟩ :=
  Approximation.affineDilation_ratio 0 _ _

theorem positiveScaleDilation_conjugate_scaled_apply
    (r : ℝ) (hr : 0 < r) (f : X →ᵈ X) (x : X) :
    ((positiveScaleDilation r hr).comp
      (f.comp (positiveScaleDilation r⁻¹ (inv_pos.mpr hr)))) (r • x)=r • f x := by
  simp only [Dilation.comp_apply, positiveScaleDilation_apply,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem positiveScaleDilation_conjugate_ratio [Nontrivial X]
    (r : ℝ) (hr : 0 < r) (f : X →ᵈ X) :
    Dilation.ratio ((positiveScaleDilation r hr).comp
      (f.comp (positiveScaleDilation r⁻¹ (inv_pos.mpr hr))))=Dilation.ratio f := by
  rw [Dilation.ratio_comp, Dilation.ratio_comp,
    positiveScaleDilation_ratio, positiveScaleDilation_ratio]
  apply NNReal.coe_injective
  change r*((Dilation.ratio f : ℝ)*r⁻¹)=(Dilation.ratio f : ℝ)
  field_simp [hr.ne']

theorem positiveScaleDilation_conjugate_image
    (r : ℝ) (hr : 0 < r) (f : X →ᵈ X) (A : Set X) :
    ((positiveScaleDilation r hr).comp (f.comp (positiveScaleDilation r⁻¹ (inv_pos.mpr hr)))) ''
      ((fun x : X => r • x) '' A)=(fun x : X => r • x) '' (f '' A) := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (positiveScaleDilation_conjugate_scaled_apply r hr f x).symm⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r • x, ⟨x, hx, rfl⟩, positiveScaleDilation_conjugate_scaled_apply r hr f x⟩

variable {I : Type*} [Fintype I] [Nontrivial X]

/-- Literal positive-scale conjugacy of the actual finite similarity system. -/
def positiveScale (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r) : SimilaritySystem I X where
  maps i := (positiveScaleDilation r hr).comp
    ((S.maps i).comp (positiveScaleDilation r⁻¹ (inv_pos.mpr hr)))
  carrier := (fun x : X => r • x) '' S.carrier
  compact := S.compact.image (by fun_prop)
  nonempty := S.nonempty.image _
  into i := by
    rintro y ⟨x, hx, rfl⟩
    exact ⟨S.maps i x, S.into i hx, (positiveScaleDilation_conjugate_scaled_apply r hr (S.maps i) x).symm⟩
  contracting i := by
    rw [positiveScaleDilation_conjugate_ratio]
    exact S.contracting i
  separated := by
    intro i j hij
    rw [positiveScaleDilation_conjugate_image, positiveScaleDilation_conjugate_image]
    apply Set.disjoint_left.mpr
    rintro y ⟨u, hu, huy⟩ ⟨v, hv, hvy⟩
    have he : u=v := Dilation.injective (positiveScaleDilation r hr)
      (by simpa only [positiveScaleDilation_apply] using huy.trans hvy.symm)
    exact Set.disjoint_left.mp (S.separated hij) hu (he.symm ▸ hv)

@[simp] theorem positiveScale_maps_apply (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r)
    (i : I) (x : X) : (S.positiveScale r hr).maps i x=r • S.maps i (r⁻¹ • x) := by
  simp only [positiveScale, Dilation.comp_apply, positiveScaleDilation_apply]

@[simp] theorem positiveScale_ratio (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r) (i : I) :
    Dilation.ratio ((S.positiveScale r hr).maps i)=Dilation.ratio (S.maps i) :=
  positiveScaleDilation_conjugate_ratio r hr (S.maps i)

@[simp] theorem positiveScale_carrier (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r) :
    (S.positiveScale r hr).carrier=(fun x : X => r • x) '' S.carrier := rfl

theorem positiveScale_maps_scaled_apply (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r)
    (i : I) (x : X) : (S.positiveScale r hr).maps i (r • x)=r • S.maps i x :=
  positiveScaleDilation_conjugate_scaled_apply r hr (S.maps i) x

theorem positiveScale_maps_image (S : SimilaritySystem I X) (r : ℝ) (hr : 0 < r)
    (i : I) (A : Set X) :
    (S.positiveScale r hr).maps i '' ((fun x : X => r • x) '' A)=
      (fun x : X => r • x) '' (S.maps i '' A) :=
  positiveScaleDilation_conjugate_image r hr (S.maps i) A

end HarmonicMeasure.SelfSimilar.SimilaritySystem

module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section


/-! Pure Haar/polar nullity from actual ordinary spherical sections.
Mathlib's actual Haar-to-sphere measure-preserving homeomorphism and Tonelli
are reused with attribution (Yury Kudryashov and Mathlib contributors,
Apache2.0). No Brownian fact or assumed absolute-continuity conclusion enters.
-/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Potential
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
  [SecondCountableTopology X] [Nontrivial X]

 theorem haar_null_of_spherical_sections (μ : Measure X) [μ.IsAddHaarMeasure]
    (B : Set X) (hB : MeasurableSet B) (hzero : (0 : X)∉B)
    (hsections : ∀ R : Ioi (0 : ℝ),μ.toSphere
      ((fun ω : Metric.sphere (0 : X) 1 => R.val • (ω : X)) ⁻¹' B)=0) : μ B=0 := by
  let C := (fun p : Metric.sphere (0 : X) 1×Ioi (0 : ℝ) =>
    ((homeomorphUnitSphereProd X).symm p : X)) ⁻¹' B
  have hC : MeasurableSet C := (by fun_prop : Continuous (fun p : Metric.sphere (0 : X) 1×Ioi (0 : ℝ) =>
    ((homeomorphUnitSphereProd X).symm p : X))).measurable hB
  have hprod : μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ X-1)) C=0 := by
    rw [Measure.prod_apply_symm hC]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun R => by
      change μ.toSphere ((fun ω => (ω,R)) ⁻¹' C)=0
      convert hsections R using 1
      congr 1)
  have hpre : (homeomorphUnitSphereProd X) ⁻¹' C=
      (Subtype.val : ({0}ᶜ : Set X) → X) ⁻¹' B := by
    ext x
    change (((homeomorphUnitSphereProd X).symm ((homeomorphUnitSphereProd X) x) : X)∈B) ↔ x.val∈B
    rw [Homeomorph.symm_apply_apply]
  have hImage : (Subtype.val : ({0}ᶜ : Set X) → X) ''
      ((Subtype.val : ({0}ᶜ : Set X) → X) ⁻¹' B)=B := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      have hx0 : x≠0 := by intro he;exact hzero (he ▸ hx)
      exact ⟨⟨x,hx0⟩,hx,rfl⟩
  have hcomap : μ.comap (Subtype.val : ({0}ᶜ : Set X) → X)
      ((Subtype.val : ({0}ᶜ : Set X) → X) ⁻¹' B)=μ B := by
    rw [comap_subtype_coe_apply (measurableSet_singleton (0 : X)).compl,hImage]
  have hm := μ.measurePreserving_homeomorphUnitSphereProd.measure_preimage hC.nullMeasurableSet
  rw [hpre,hcomap,hprod] at hm
  exact hm

 theorem haar_null_of_normalized_spheres_outside_ball (μ : Measure X) [μ.IsAddHaarMeasure]
    (B : Set X) (hB : MeasurableSet B) (r : ℝ) (hr : 0 < r)
    (houtside : B⊆(Metric.closedBall (0 : X) r)ᶜ)
    (hnull : ∀ R : ℝ,r < R →
      ((μ.toSphere univ)⁻¹ • Measure.map
        (fun ω : Metric.sphere (0 : X) 1 => R • (ω : X)) μ.toSphere) B=0) : μ B=0 := by
  have hzero : (0 : X)∉B := fun h => houtside h (Metric.mem_closedBall_self hr.le)
  apply haar_null_of_spherical_sections μ B hB hzero
  intro R
  by_cases hR : r < R.val
  · have hn := hnull R.val hR
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hB] at hn
    exact (mul_eq_zero.mp hn).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top μ.toSphere univ))
  · have hRr : R.val ≤ r := le_of_not_gt hR
    have he : (fun ω : Metric.sphere (0 : X) 1 => R.val • (ω : X)) ⁻¹' B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ω hω
      apply houtside hω
      have hnorm : ‖(ω : X)‖=1 := mem_sphere_zero_iff_norm.mp ω.property
      simpa only [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg R.property.le,hnorm,mul_one] using hRr
    rw [he,measure_empty]

end HarmonicMeasure.Potential

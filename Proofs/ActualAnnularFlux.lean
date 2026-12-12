module

public import LocalHarmonicTest
public import AnnularHarmonicConstruction
public import NewtonianCompactPotential

@[expose] public section


/-! The literal normalized annular vacancy has a genuine probability source.
Its unit compact-test flux is derived from the actual conditional cylinder
probability, Newtonian weak PDE and true harmonic H_w construction. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_annular_unit_test_flux (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0)
    (φ : Euclidean d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hSupp : tsupport φ⊆ball (0 : Euclidean d) 2) (hOne : ∀ y∈S.attractor,φ y=1) :
    Integrable (fun x => normalizedCylinderVacancy d S ν w x*Δ φ x) ∧
      (∫ x,normalizedCylinderVacancy d S ν w x*Δ φ x)=1 := by
  let σ : Measure (Euclidean d) := conditionalCylinderSource S ν w
  letI : IsProbabilityMeasure σ := conditionalCylinderSource_probability S ν w hp
  let H : Euclidean d → ℝ := normalizedCylinderHarmonicCandidate d S ν w
  let P : Euclidean d → ℝ := fun x => (newtonianPotential d σ x).toReal
  have hH := normalizedCylinderHarmonicCandidate_contDiffOn d S hd hHom ν hcap hE _ isOpen_ball hB w
  have hLap (x : Euclidean d) (hx : x∈ball (0 : Euclidean d) 2) : Δ H x=0 :=
    normalizedCylinderHarmonicCandidate_laplacian d S hd hHom ν hcap hE _ isOpen_ball hB w x hx
  obtain ⟨hHI,hH0⟩ := integral_harmonic_mul_laplacian_zero d H φ _ isOpen_ball hH hLap hφ hcφ hSupp
  obtain ⟨hPI,hPE⟩ := newtonianPotential_weak_equation_of_compact_source d hd σ
    S.attractor S.attractor_compact (conditionalCylinderSource_carried S ν w) hφ hcφ
  have hInt : (∫ y,φ y ∂σ)=1 := by
    calc
      (∫ y,φ y ∂σ)=∫ _y,(1 : ℝ) ∂σ := by
        apply integral_congr_ae
        filter_upwards [show ∀ᵐ y ∂σ,y∈S.attractor from ae_iff.mpr (conditionalCylinderSource_carried S ν w)] with y hy
        exact hOne y hy
      _=1 := by simp
  have hPoint (x : Euclidean d) :
      normalizedCylinderVacancy d S ν w x*Δ φ x=H x*Δ φ x+P x*(-Δ φ x) := by
    dsimp only [H,P,σ,normalizedCylinderHarmonicCandidate]
    ring
  refine ⟨(hHI.add hPI).congr (ae_of_all _ fun x => (hPoint x).symm),?_⟩
  calc
    (∫ x,normalizedCylinderVacancy d S ν w x*Δ φ x)=∫ x,H x*Δ φ x+P x*(-Δ φ x) :=
      integral_congr_ae (ae_of_all _ hPoint)
    _=(∫ x,H x*Δ φ x)+(∫ x,P x*(-Δ φ x)) := integral_add hHI hPI
    _=1 := by rw [hH0,hPE,hInt,zero_add]

end HarmonicMeasure.Annular

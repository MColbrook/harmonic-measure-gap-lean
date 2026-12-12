module

public import HilbertHarmonicC3Bound
public import AnnularActualBounds
public import NewtonianSourceJets

@[expose] public section


/-! Word-uniform actual local C3 estimates for H_w and U_w. The harmonic
part is controlled by proved interior estimates; the conditional potential
part is controlled by the actual compact-source derivatives. -/
noncomputable section
open Filter Set MeasureTheory Metric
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

theorem actual_Hw_uniform_C3_bound (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹) :
    ∃ C : ℝ,0<C ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ x∈closedBall (0 : Euclidean d) (11/8),∀ n : ℕ,n≤3 →
        ‖iteratedFDeriv ℝ n (normalizedCylinderHarmonicCandidate d S ν w) x‖≤C := by
  obtain ⟨C,hC,hAll⟩ := hilbert_harmonic_uniform_C3_bound d (by omega)
    ((28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal) (by positivity)
  refine ⟨C,hC,?_⟩
  intro w hp x hx n hn
  obtain ⟨hc,hh,hpos,_hi,_hInt⟩ := actual_normalized_harmonic_word_family d S hd hHom hB ν hcap hE w hp
  apply hAll _ hc hh (fun y hy => ?_) x hx n hn
  rw [abs_of_nonneg (hpos y)]
  exact actual_Hw_uniform_upper d S hd hHom hB hHalf ν hcap hE w hp y hy

theorem actual_Uw_uniform_local_C3_bound (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (δ : ℝ) (hδ : 0<δ) (A U : Set (Euclidean d)) (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A⊆U)
    (hCore : A⊆closedBall (0 : Euclidean d) (11/8))
    (hsep : ∀ x∈U,∀ y∈S.attractor,2*δ≤‖x-y‖) :
    ∃ C : ℝ,0<C ∧ ∀ w : List I,ν (symbolicCylinder w)≠0 →
      ∀ x∈A,∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (normalizedCylinderVacancy d S ν w) x‖≤C := by
  obtain ⟨CH,hCH,hH⟩ := actual_Hw_uniform_C3_bound d S hd hHom hB hHalf ν hcap hE
  obtain ⟨CP,hCP,hP⟩ := newtonianPotential_uniform_C3_of_separated d hd hδ A U S.attractor
    hA S.attractor_compact hU hAU hsep
  refine ⟨CH+CP,by positivity,?_⟩
  intro w hp x hx n hn
  let μ := conditionalCylinderSource S ν w
  letI : IsProbabilityMeasure μ := conditionalCylinderSource_probability S ν w hp
  have hμ : μ S.attractorᶜ=0 := conditionalCylinderSource_carried S ν w
  obtain ⟨hp₀,hp₁,hp₂,hp₃⟩ := hP μ inferInstance hμ x hx
  have hPn := iterated_derivative_norms_le_of_nested
    (fun z => (newtonianPotential d μ z).toReal) x CP hp₀ hp₁ hp₂ hp₃ n hn
  have hHC := (actual_normalized_harmonic_word_family d S hd hHom hB ν hcap hE w hp).1
  have hx2 : x∈ball (0 : Euclidean d) 2 :=
    closedBall_subset_ball (by norm_num) (hCore hx)
  have hxK : x∈S.attractorᶜ := by
    intro hxK
    have hs := hsep x (hAU hx) x hxK
    simp only [sub_self,norm_zero] at hs
    linarith
  have hPC := newtonianPotential_contDiffOn_compl d hd μ S.attractor S.attractor_compact hμ
  have heq : normalizedCylinderVacancy d S ν w=
      normalizedCylinderHarmonicCandidate d S ν w-(fun z => (newtonianPotential d μ z).toReal) := by
    funext y
    simp only [normalizedCylinderHarmonicCandidate,Pi.sub_apply,μ]
    ring
  rw [heq,iteratedFDeriv_sub_apply
    (((hHC x hx2).contDiffAt (isOpen_ball.mem_nhds hx2)).of_le (by simp))
    (((hPC x hxK).contDiffAt (S.attractor_compact.isClosed.isOpen_compl.mem_nhds hxK)).of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hH w hp x (hCore hx) n hn) hPn)

end HarmonicMeasure.Annular

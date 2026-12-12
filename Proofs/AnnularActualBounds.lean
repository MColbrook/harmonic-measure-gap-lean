module

public import AnnularNativeBridge

@[expose] public section


/-! Literal uniform H_w and U_w bounds, derived from actual harmonic
construction and actual equilibrium normalization, followed by genuine
local smoothness/harmonicity of U_w off the attractor. -/
noncomputable section
open Filter Set MeasureTheory Metric InnerProductSpace
open HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace HarmonicMeasure.Annular
open Potential
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable (d : ℕ) [NeZero d] (S : SimilaritySystem I (Euclidean d))

theorem actual_Hw_uniform_upper (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0) :
    ∀ y∈closedBall (0 : Euclidean d) (3/2),normalizedCylinderHarmonicCandidate d S ν w y≤
      (28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal := by
  obtain ⟨hH,hLap,hPos,_hi,hInt⟩ := actual_normalized_harmonic_word_family d S hd hHom hB ν hcap hE w hp
  have hμ : ∀ᵐ y ∂(S.codedMeasure ν),y∈closedBall (0 : Euclidean d) (1/2) := by
    filter_upwards [show ∀ᵐ y ∂(S.codedMeasure ν),y∈S.attractor from
      ae_iff.mpr (S.codedMeasure_carried_by_attractor ν)] with y hy
    exact hHalf hy
  exact normalized_hilbert_harmonic_uniform_upper (by omega : 0<d)
    (normalizedCylinderHarmonicCandidate d S ν w) hH hLap (fun y _ => hPos y)
    (S.codedMeasure ν) hμ _ hInt

theorem actual_Uw_uniform_upper (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0) :
    ∀ y∈closedBall (0 : Euclidean d) (3/2),normalizedCylinderVacancy d S ν w y≤
      (28 : ℝ)^d*((newtonianCapacityOn d S.attractor)⁻¹).toReal := by
  intro y hy
  exact (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
    (actual_Hw_uniform_upper d S hd hHom hB hHalf ν hcap hE w hp y hy)

theorem actual_Uw_contDiffOn_off_attractor (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (normalizedCylinderVacancy d S ν w)
      (ball (0 : Euclidean d) 2\S.attractor) := by
  letI : IsProbabilityMeasure (conditionalCylinderSource S ν w) := conditionalCylinderSource_probability S ν w hp
  have hH := normalizedCylinderHarmonicCandidate_contDiffOn d S hd hHom ν hcap hE _ isOpen_ball hB w
  have hP := newtonianPotential_contDiffOn_compl d hd (conditionalCylinderSource S ν w)
    S.attractor S.attractor_compact (conditionalCylinderSource_carried S ν w)
  have he : EqOn (normalizedCylinderVacancy d S ν w)
      (normalizedCylinderHarmonicCandidate d S ν w-
        (fun y => (newtonianPotential d (conditionalCylinderSource S ν w) y).toReal))
      (ball (0 : Euclidean d) 2\S.attractor) := by
    intro y _
    simp only [Pi.sub_apply,normalizedCylinderHarmonicCandidate,add_sub_cancel_right]
  exact (contDiffOn_congr he).2 ((hH.mono diff_subset).sub (hP.mono (fun _ hx => hx.2)))


theorem actual_Uw_harmonic_off_attractor (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (w : List I) (hp : ν (symbolicCylinder w)≠0)
    (y : Euclidean d) (hy : y∈ball (0 : Euclidean d) 2\S.attractor) :
    Δ (normalizedCylinderVacancy d S ν w) y=0 := by
  letI : IsProbabilityMeasure (conditionalCylinderSource S ν w) := conditionalCylinderSource_probability S ν w hp
  let H := normalizedCylinderHarmonicCandidate d S ν w
  let P : Euclidean d → ℝ := fun x => (newtonianPotential d (conditionalCylinderSource S ν w) x).toReal
  have hH : ContDiffAt ℝ 2 H y :=
    (((normalizedCylinderHarmonicCandidate_contDiffOn d S hd hHom ν hcap hE _ isOpen_ball hB w) y hy.1).contDiffAt
      (isOpen_ball.mem_nhds hy.1)).of_le (by norm_num)
  have hP : ContDiffAt ℝ 2 P y :=
    (((newtonianPotential_contDiffOn_compl d hd (conditionalCylinderSource S ν w)
      S.attractor S.attractor_compact (conditionalCylinderSource_carried S ν w)) y hy.2).contDiffAt
      (S.attractor_compact.isClosed.isOpen_compl.mem_nhds hy.2)).of_le (by norm_num)
  have he : normalizedCylinderVacancy d S ν w=H-P := by
    funext x
    simp only [H,P,Pi.sub_apply,normalizedCylinderHarmonicCandidate,add_sub_cancel_right]
  have hSub : Δ (H-P) y=Δ H y-Δ P y := hH.laplacian_sub hP
  have hHz : Δ H y=0 := normalizedCylinderHarmonicCandidate_laplacian d S hd hHom ν hcap hE
    _ isOpen_ball hB w y hy.1
  have hPz : Δ P y=0 := newtonianPotential_harmonic_off_source d hd (conditionalCylinderSource S ν w)
    S.attractor S.attractor_compact (conditionalCylinderSource_carried S ν w) y hy.2
  rw [he,hSub,hHz,hPz,sub_self]

end HarmonicMeasure.Annular


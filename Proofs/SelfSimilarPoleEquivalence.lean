module

public import CanonicalPoleEquivalence
public import GeometricSelfSimilarComplement
public import NativeSemanticBridge

@[expose] public section


/-! Manuscript799 for EACH pole of the literal geometric self-similar class.
Complement connectedness is proved from its actual finite-ball geometry; the
canonical probability is the actual energy-minimizing measure. Polewise null
sets and mutual absolute continuity are conclusions, not assumptions. -/
noncomputable section
open Set Filter MeasureTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.SelfSimilar
open scoped ENNReal NNReal Topology
namespace HarmonicMeasure.Paper
variable {I : Type*} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
  [MeasurableSpace I] [BorelSpace I]
variable {d : ℕ} [NeZero d]

theorem canonical_geometric_selfSimilar_mutually_ac_each_pole
    (S : SimilaritySystem I (Euclidean d)) (hd : 3≤d) (R : ℝ) (hR : 0<R)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R))))
    (hcap : newtonianCapacityOn d S.attractor≠0) (x : Euclidean d) (hx : x∉S.attractor) :
    ((canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) ≪
      Heat.brownianExitLaw d S.attractorᶜ S.attractor_compact.isClosed.isOpen_compl x) ∧
      (Heat.brownianExitLaw d S.attractorᶜ S.attractor_compact.isClosed.isOpen_compl x ≪
        (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d))) := by
  have hConn := (geometric_selfSimilar_complement_isConnected S (by omega) R hR hHom hHalf hInto hSep).isPreconnected
  exact Heat.canonicalEquilibriumProbability_mutually_ac_brownian_of_preconnected d hd
    S.attractor S.attractor_compact hcap hConn x hx

theorem canonical_geometric_selfSimilar_same_null_sets_each_pole
    (S : SimilaritySystem I (Euclidean d)) (hd : 3≤d) (R : ℝ) (hR : 0<R)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (R/2))
    (hInto : ∀ i,S.maps i '' closedBall (0 : Euclidean d) (2*R)⊆ball 0 R)
    (hSep : Pairwise (fun i j => Disjoint
      (S.maps i '' closedBall (0 : Euclidean d) (2*R))
      (S.maps j '' closedBall (0 : Euclidean d) (2*R))))
    (hcap : newtonianCapacityOn d S.attractor≠0) (x : Euclidean d) (hx : x∉S.attractor) :
    ∀ B : Set (Euclidean d),
      (canonicalEquilibriumProbability d hd S.attractor S.attractor_compact hcap : Measure (Euclidean d)) B=0 ↔
        Analytic.harmonicMeasure S.attractorᶜ S.attractor_compact.isClosed.isOpen_compl x B=0 := by
  obtain ⟨hπν,hνπ⟩ := canonical_geometric_selfSimilar_mutually_ac_each_pole S hd R hR hHom hHalf hInto hSep hcap x hx
  intro B
  rw [Heat.native_harmonicMeasure_eq_brownianExitLaw]
  exact ⟨fun h => hνπ h,fun h => hπν h⟩

end HarmonicMeasure.Paper

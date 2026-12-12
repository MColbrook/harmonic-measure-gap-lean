module

public import FullSetCapacitaryApproximation
public import FullSetMeshDimension
public import PrescribedMeshEnlargement

@[expose] public section


/-! The genuine single-scale base branch of the normalized approximation.
Actual whole-source nets, slow-L energy convergence, actual canonical exact
 dimensions and prescribed closed-ball enlargements are assembled below. -/
noncomputable section
set_option autoImplicit false
open Set Function MeasureTheory Metric Filter
open HarmonicMeasure.Potential HarmonicMeasure.Symbolic HarmonicMeasure.SelfSimilar
open scoped NNReal ENNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def fullSetMeshSystem (d : ℕ) [NeZero d] (E : Set (Euclidean d)) (hE : IsCompact E)
    (hz : ∀ x∈E, ‖x‖ ≤ (1/4 : ℝ)) (L : ℕ → NNReal)
    (hL : ∀ n, (4 : NNReal) ≤ L n) (n : ℕ) :
    SimilaritySystem (Fin (fullSetMeshSequence d E hE n).card) (Euclidean d) :=
  (fullSetMeshSequence d E hE n).system (coarseMesh_le_one n) hz (L n) (hL n)

theorem fullSetMeshSystem_common_ratio (d : ℕ) [NeZero d]
    (E : Set (Euclidean d)) (hE : IsCompact E) (hz : ∀ x∈E, ‖x‖ ≤ (1/4 : ℝ))
    (L : ℕ → NNReal) (hL : ∀ n, (4 : NNReal) ≤ L n) (n : ℕ)
    (i : Fin (fullSetMeshSequence d E hE n).card) :
    Dilation.ratio ((fullSetMeshSystem d E hE hz L hL n).maps i) = coarseMesh n / L n := by
  dsimp only [fullSetMeshSystem,FiniteMeshAssignment.system]
  rw [meshAffineSystem_ratio]
  change (fullSetMeshSequence d E hE n).mesh i / L n = coarseMesh n / L n
  exact congrArg (fun k : NNReal => k / L n)
    (fullSetUniformMeshAssignment_mesh E hE (coarseMesh n) (coarseMesh_ne_zero n) i)

set_option backward.isDefEq.respectTransparency false in
theorem exists_normalized_full_set_base_approximation
    (d : ℕ) [NeZero d] (hd : 3 ≤ d)
    (E : Set (Euclidean d)) (hE : IsCompact E)
    (hcapE : newtonianCapacityOn d E ≠ 0)
    (hz : ∀ x∈E, ‖x‖ ≤ (1/4 : ℝ)) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∃ L : ℕ → NNReal, ∃ hL : ∀ n, (4 : NNReal) ≤ L n,
      Monotone L ∧ Tendsto (fun n => (L n : ℝ)) atTop atTop ∧
      ∃ r : ℕ → ℕ, StrictMono r ∧ Tendsto r atTop atTop ∧
      ∃ hcap : ∀ j, newtonianCapacityOn d (fullSetMeshSystem d E hE hz L hL (r j)).attractor ≠ 0,
        Tendsto (fun j => newtonianCapacityOn d (fullSetMeshSystem d E hE hz L hL (r j)).attractor)
          atTop (𝓝 (newtonianCapacityOn d E)) ∧
        Tendsto (fun j => canonicalEquilibriumProbability d hd
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor_compact (hcap j)) atTop
          (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
        Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor_compact) atTop
          (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) ∧
        (∀ j, (fullSetMeshSystem d E hE hz L hL (r j)).attractor ⊆ ball (0 : Euclidean d) (1/2) ∧
          Pairwise (fun i i' => Disjoint
            ((fullSetMeshSystem d E hE hz L hL (r j)).maps i '' closedBall (0 : Euclidean d) (A j))
            ((fullSetMeshSystem d E hE hz L hL (r j)).maps i' '' closedBall (0 : Euclidean d) (A j))) ∧
          (∀ i, (fullSetMeshSystem d E hE hz L hL (r j)).maps i '' closedBall (0 : Euclidean d) (A j)
            ⊆ ball (0 : Euclidean d) 1) ∧
          ∀ i, Dilation.ratio ((fullSetMeshSystem d E hE hz L hL (r j)).maps i)
            = coarseMesh (r j) / L (r j)) ∧
        ∃ s : ℕ → NNReal, ∀ j,
          IsExactDimensional (canonicalEquilibriumProbability d hd
            (fullSetMeshSystem d E hE hz L hL (r j)).attractor
            (fullSetMeshSystem d E hE hz L hL (r j)).attractor_compact (hcap j) : Measure (Euclidean d)) (s j) ∧
          upperHausdorffDim (canonicalEquilibriumProbability d hd
            (fullSetMeshSystem d E hE hz L hL (r j)).attractor
            (fullSetMeshSystem d E hE hz L hL (r j)).attractor_compact (hcap j) : Measure (Euclidean d))
            = (s j : ENNReal) ∧ (d : ℝ)-2 ≤ (s j : ℝ) := by
  obtain ⟨L,hL,hMono,hLlim,_hprod,_hquot,_hlog,_hlog2,n1,hcapTail,hCap,hProb,hCharge⟩ :=
    exists_full_set_uniform_mesh_capacitary_approximation d hd E hE hcapE hz
  have hLtail : Tendsto (fun j => (L (j+n1) : ℝ)) atTop atTop :=
    hLlim.comp (tendsto_add_atTop_nat n1)
  obtain ⟨t,htMono,htLim,htScale⟩ :=
    exists_strictMono_mesh_enlargement_subsequence (fun j => L (j+n1)) hLtail A
  let r : ℕ → ℕ := fun j => t j + n1
  have hrMono : StrictMono r := fun i j hij => Nat.add_lt_add_right (htMono hij) n1
  have hrLim : Tendsto r atTop atTop := (tendsto_add_atTop_nat n1).comp htLim
  have hcap : ∀ j, newtonianCapacityOn d (fullSetMeshSystem d E hE hz L hL (r j)).attractor ≠ 0 :=
    fun j => hcapTail (t j)
  have hCap' := hCap.comp htLim
  have hProb' := hProb.comp htLim
  have hCharge' := hCharge.comp htLim
  refine ⟨L,hL,hMono,hLlim,r,hrMono,hrLim,hcap,hCap',hProb',hCharge',?_,?_⟩
  · intro j
    have hGeometry := (fullSetMeshSequence d E hE (r j)).system_expanded_balls
      (coarseMesh_le_one (r j)) hz (L (r j)) (hL (r j)) (A j) (hA j) (htScale j)
    exact ⟨(fullSetMeshSequence d E hE (r j)).attractor_subset_halfBall
      (coarseMesh_le_one (r j)) hz (L (r j)) (hL (r j)),hGeometry.1,hGeometry.2,
      fun i => fullSetMeshSystem_common_ratio d E hE hz L hL (r j) i⟩
  · have hEach (j : ℕ) : ∃ s : NNReal,
        IsExactDimensional (canonicalEquilibriumProbability d hd
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor_compact (hcap j) : Measure (Euclidean d)) s ∧
        upperHausdorffDim (canonicalEquilibriumProbability d hd
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor
          (fullSetMeshSystem d E hE hz L hL (r j)).attractor_compact (hcap j) : Measure (Euclidean d))
          = (s : ENNReal) ∧ (d : ℝ)-2 ≤ (s : ℝ) := by
      let Q := fullSetMeshSequence d E hE (r j)
      exact meshAffineSystem_canonical_exact_dimension_lower d hd Q.centre Q.mesh Q.mesh_ne_zero
        (fun i => (Q.mesh_le i).trans (coarseMesh_le_one (r j)))
        (fun i => hz _ (Q.centre_mem i)) Q.separated (L (r j)) (hL (r j)) (hcap j)
    choose s hs using hEach
    exact ⟨s,hs⟩

end HarmonicMeasure.Approximation

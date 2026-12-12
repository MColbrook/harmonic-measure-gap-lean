module

public import AnnularCompactLocalization
public import AnnularPositiveHeatFamily
public import LocalHeatGluing

@[expose] public section


/-! True word-uniform C2 convergence at heat time zero on the manuscript's
literal annular core. Every polynomial, cutoff, localization and tail input
is derived from the genuine equilibrium/geometry data. The genuine Lemma2.3
adjacent-cylinder lower bound remains explicit. -/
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

theorem actual_annular_heat_C2_zero_limit (hd : 3≤d)
    (hHom : ∀ i y,S.maps i y=S.maps i 0+(Dilation.ratio (S.maps i) : ℝ) • y)
    (hB : ball (0 : Euclidean d) 2⊆S.carrier)
    (hHalf : S.attractor⊆closedBall (0 : Euclidean d) (1/2))
    (hInto : ∀ i,MapsTo (S.maps i) (closedBall (0 : Euclidean d) 1) (closedBall 0 1))
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hlower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w))) :
    ∀ ε : ℝ,0<ε → ∀ᶠ η : ℝ in 𝓝[>] 0,∀ w : List I,
      ∀ x∈annularCore d S,∀ n : ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n (normalizedHeatVacancy d S ν w η) x-
          iteratedFDeriv ℝ n (normalizedCylinderVacancy d S ν w) x‖≤ε := by
  obtain ⟨P,C,hC,hBound⟩ := actual_Uw_common_norm_polynomial_bound d S hd hHom hB hHalf hInto ν
    hcap hE p hp hp1 hlower
  obtain ⟨χ,hχ,hχBounds,hχComp,r,hr,hPlateau,M,hM,hLocal⟩ :=
    actual_annular_common_localization d S hd hHom hB hHalf ν hcap hE
  have hMass := actual_cylinder_mass_positive_of_adjacent_lower d S ν p hp hlower
  have hPrefix (w : List I) : ν (symbolicCylinder w)≠0 :=
    actual_prefix_mass_ne_zero_of_real_pos d S ν w (hMass w)
  intro ε hε
  filter_upwards [local_heat_C2_approx_uniform d P C M 1 r hC.le hM.le (by norm_num) hr ε hε] with η hη
  intro w x hx n hn
  obtain ⟨hL,hLComp,hLBound⟩ := hLocal w (hPrefix w)
  apply hη (normalizedCylinderVacancy d S ν w) (localizedVacancy d S ν χ w)
    (normalizedCylinderVacancy_measurable d S ν w) (hBound w) hL hLComp hLBound x _ _ n hn
  · simpa only [mem_closedBall,dist_zero_right] using (annularCore_compact_subset d S hHom).2.2 hx
  · intro y hy
    unfold localizedVacancy
    rw [hPlateau x hx y hy,one_mul]

end HarmonicMeasure.Annular

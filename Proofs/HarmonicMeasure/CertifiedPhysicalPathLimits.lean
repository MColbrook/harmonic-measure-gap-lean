module

public import HarmonicMeasure.PhysicalMatchingAsymptotics
public import HarmonicMeasure.CanonicalRieszBudget
public import HarmonicMeasure.SphereHitMassLimits
public import HarmonicMeasure.CertifiedCapacitaryApproximation
public import HarmonicMeasure.CoarsePieceDistance

@[expose] public section


/-! The matching theorem is applied to the literal certified physical nearest
assignments and their genuine attractors. Source missing mass and coarse-hit
error are discharged from the existing construction and path oscillation.
The auxiliary energy budget is derived from actual capacity convergence. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation.CertifiedApproximationSequence
open MarkovProcess HarmonicMeasure.Heat
set_option maxHeartbeats 800000

set_option backward.isDefEq.respectTransparency false in
 theorem brownian_matching_on_valid_tail
    {d C0 : ℕ} [NeZero d] (hd : 3 ≤ d)
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFE : F⊆E)
    (hFmass : (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d)) F≠0)
    (c η : ℝ) (hc : 0 < c) (G : ℕ → Set (GridSpace d)) (hGF : ∀ n,G n⊆F)
    (hC0 : 1 ≤ C0)
    (C : CertifiedApproximationSequence d
      (ProbabilityTheory.cond (canonicalEquilibriumProbability d hd E hE hcapE) F) E F c G C0 η)
    (tail : ℕ) (δ : ℕ → ℝ)
    (hA : ∀ j,5 ≤ (2 : ℝ)^(bufferWeight c C.bands ((j+tail)+C.shift)/capacityWeightBound d))
    (hδ : ∀ j,4*(coarseMesh ((j+tail)+C.shift) : ℝ) ≤ δ j)
    (hOsc : Tendsto (fun j =>
      brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
        (hitIntervalOscillationEvent E (coarseMesh ((j+tail)+C.shift) : ℝ) (δ j/2)))
      atTop (𝓝 0))
    (L : ℕ → NNReal) (hL : ∀ j,(4 : NNReal) ≤ L j)
    (hWL : Tendsto (fun j => bufferWeight c C.bands ((j+tail)+C.shift)/(L j : ℝ)^(d-2)) atTop atTop) :
    let Q := fun j => C.physicalAssignment hd hE hF.measurableSet hFE hGF hC0
      (j+tail) (hA j) (δ j) (hδ j)
    let S := fun j => (Q j).system (coarseMesh_le_one _) hz (L j) (hL j)
    let K := fun j => (S j).attractor
    (∀ j,newtonianCapacityOn d (K j)≠0) →
    Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E)) →
    Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j) ((S j).attractor_compact)) atTop
      (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) →
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    ∃ j0 : ℕ,
      let A := fun j => physicalMatchingEvent (C.stage (((j+j0)+tail))) F (L (j+j0))
        ((by norm_num : (2 : NNReal) ≤ 4).trans (hL (j+j0))) (K (j+j0))
      let Hn := fun j => brownianHitEvent d (K (j+j0))ᶜ
        (⋃ i : Fin C.bands,(C.stage ((j+j0)+tail)).finePieceUnion i (L (j+j0))
          ((by norm_num : (2 : NNReal) ≤ 4).trans (hL (j+j0))) (K (j+j0)))
      Tendsto (fun j => ν (brownianHitEvent d Eᶜ F\A j)+ν (Hn j\A j)) atTop (𝓝 0) ∧
      Tendsto (fun j => ν (A j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F))) ∧
      Tendsto (fun j => ν (Hn j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F))) := by
  intro Q S K hcapK hCap hWeak ν
  let μ := canonicalEquilibriumProbability d hd E hE hcapE
  have hK (j : ℕ) : IsCompact (K j) := (S j).attractor_compact
  obtain ⟨B,hB,hBudget⟩ := exists_uniform_canonical_riesz_energy_budget d hd E hcapE K hK hcapK hCap
  obtain ⟨j0,hBudgetTail⟩ := eventually_atTop.mp hBudget
  refine ⟨j0,?_⟩
  let t := fun j : ℕ => j+j0
  let st := fun j : ℕ => (t j+tail)+C.shift
  let Cn := fun j => C.stage (t j+tail)
  let Ln := fun j => L (t j)
  let hLn := fun j => (by norm_num : (2 : NNReal) ≤ 4).trans (hL (t j))
  let Kn := fun j => K (t j)
  let β := fun j => canonicalEquilibriumProbability d hd (Kn j) (hK (t j)) (hcapK (t j))
  have ht : Tendsto t atTop atTop := tendsto_add_atTop_nat j0
  have hst : Tendsto st atTop atTop :=
    ((tendsto_add_atTop_nat C.shift).comp (tendsto_add_atTop_nat tail)).comp ht
  have hKball (j : ℕ) : Kn j⊆Metric.closedBall 0 (1/2 : ℝ) :=
    ((Q (t j)).attractor_subset_halfBall (coarseMesh_le_one _) hz (Ln j) (hL (t j))).trans
      Metric.ball_subset_closedBall
  have hFixed (j : ℕ) : (Cn j).allPieceUnion F (δ (t j)) (coarseMesh (st j))
      (coarseMesh_ne_zero _) (Ln j) (hLn j) (Kn j)=Kn j := by
    simpa only [Cn,Kn,K,Q,S,physicalAssignment,st,Ln,hLn,μ] using
      (C.stage (t j+tail)).physical_assignment_allPieceUnion_eq_attractor hd hE F
        hF.measurableSet hFE (hGF (st j))
        (by simpa only [one_mul] using Nat.mul_le_mul_right (st j) hC0)
        (C.bandwidth_bound (st j)).1 (C.admissible (t j+tail)).2.2 (hA (t j))
        (δ (t j)) (coarseMesh (st j)) (coarseMesh_ne_zero _) (coarseMesh_le_one _)
        (dyadicRadius_le_coarseMesh _) (hδ (t j)) hz (Ln j) (hL (t j))
  have hEfull : (μ : Measure (GridSpace d)) Eᶜ=0 :=
    canonicalEquilibriumProbability_carried d hd E hE hcapE
  have hFne : F.Nonempty := by
    by_contra hn
    exact hFmass (by rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty])
  have hOriginal := ((C.original_measure_limits hE.measurableSet hEfull
    hF.isClosed hFne hFmass).1.comp (tendsto_add_atTop_nat tail)).comp ht
  have hEB : E⊆Metric.ball 0 (2 : ℝ) := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    exact (hz x hx).trans_lt (by norm_num)
  have hSourceLoss : Tendsto (fun j => ν (brownianHitEvent d Eᶜ
      (F\bufferTrim C.bands F (Cn j).inner (Cn j).outer))) atTop (𝓝 0) :=
    tendsto_sphere_source_missing_hit_mass_zero d hd E hE hEB hcapE F hF.measurableSet
      (fun j => bufferTrim C.bands F (Cn j).inner (Cn j).outer)
      (fun j => C.trim_measurable (t j+tail)) hOriginal
  let Coarse := fun j => ⋃ v : coarseSites E F (δ (t j)) (coarseMesh (st j)),
    affineDilation (v : GridSpace d) (coarseMesh (st j)/Ln j)
      (div_ne_zero (coarseMesh_ne_zero _) (ne_of_gt
        (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) (hLn j)))) '' Kn j
  have hCoarse : Tendsto (fun j => ν (coarseLandingBeforeSourceEvent d E F (Kn j) (Coarse j)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hOsc.comp ht) (Eventually.of_forall (fun _ => bot_le))
    apply Eventually.of_forall
    intro j
    have hkpos : (0 : ℝ) < coarseMesh (st j) := by
      exact_mod_cast (pos_iff_ne_zero.mpr (coarseMesh_ne_zero (st j)))
    apply measure_mono
    apply coarseLandingBeforeSourceEvent_subset_oscillation d E F (Kn j)
      (Coarse j) (coarseMesh (st j) : ℝ) (δ (t j)) (by linarith only [hkpos,hδ (t j)])
      (hδ (t j)) ((Q (t j)).attractor_subset_cthickening (coarseMesh_le_one _) hz
        (Ln j) (hL (t j)))
    exact coarse_site_piece_union_distance_lower E F (Kn j) (hKball j) (δ (t j))
      (coarseMesh (st j)) (Ln j) (coarseMesh_ne_zero _) (hLn j)
      (fun v : coarseSites E F (δ (t j)) (coarseMesh (st j)) => (v : GridSpace d))
      (fun v => v.property)
  have hWLtail : Tendsto (fun j => bufferWeight c C.bands (st j)/(Ln j : ℝ)^(d-2))
      atTop atTop := hWL.comp ht
  have hW : Tendsto (fun j => bufferWeight c C.bands (st j)) atTop atTop :=
    (bufferWeight_tendsto_atTop c hc C.bands C.bands_pos).comp hst
  have hResult := physicalMatchingEvent_two_sided_errors_tendsto_zero d C.bands hd
    (ProbabilityTheory.cond μ F) E F hE hF hEB st (fun j => C0*st j)
    (fun j => C.bandwidth (st j)) (fun j => bufferCount (st j))
    (fun j => G (st j)) (fun j => bufferWeight c C.bands (st j)) Cn
    (fun j => (C.admissible (t j+tail)).2.2) (fun j => hA (t j))
    (fun j => hGF (st j)) hst (fun j => δ (t j))
    (fun j => coarseMesh (st j)) Ln (fun j => coarseMesh_ne_zero _) hLn
    (fun j => dyadicRadius_le_coarseMesh _) (fun j => hδ (t j)) Kn
    (fun j => hK (t j)) hKball hFixed β
    (fun j => canonicalEquilibriumProbability_carried d hd (Kn j) (hK (t j)) (hcapK (t j)))
    B (fun j => hBudgetTail (t j) (by dsimp only [t];omega)) hW hWLtail
    (hWeak.comp ht) hSourceLoss hCoarse
  exact hResult

end HarmonicMeasure.Approximation.CertifiedApproximationSequence

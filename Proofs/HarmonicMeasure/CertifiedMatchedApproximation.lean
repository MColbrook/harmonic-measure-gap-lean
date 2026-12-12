module

public import HarmonicMeasure.CertifiedPhysicalPathLimits
public import HarmonicMeasure.CertifiedAssignmentCongruence

@[expose] public section


/-! A genuinely constructed physical self-similar approximation with actual
capacity/probability/charge convergence AND the complete two-sided Brownian
hit-match. Delta is chosen from the actual Brownian path law before the slow
separation sequence. Exact dimension and its entropy lower bound are separate
subsequent conclusions, not claimed in this construction theorem. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
open MarkovProcess HarmonicMeasure.Heat
set_option maxHeartbeats 1000000

def HasMatchedPhysicalCapacitaryApproximation
    {d C0 : ℕ} [NeZero d] (hd : 3 ≤ d)
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFE : F⊆E)
    (c η : ℝ) (G : ℕ → Set (GridSpace d)) (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0)
    (C : CertifiedApproximationSequence d
      (ProbabilityTheory.cond (canonicalEquilibriumProbability d hd E hE hcapE) F) E F c G C0 η) : Prop :=
  ∃ tail : ℕ,∃ δ : ℕ → ℝ,∃ L : ℕ → NNReal,
    ∃ hA : ∀ j,5 ≤ (2 : ℝ)^(bufferWeight c C.bands ((j+tail)+C.shift)/capacityWeightBound d),
    ∃ hδ : ∀ j,4*(coarseMesh ((j+tail)+C.shift) : ℝ) ≤ δ j,
    ∃ hL : ∀ j,(4 : NNReal) ≤ L j,
      (∀ j,0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
      Monotone L ∧ Tendsto (fun j => (L j : ℝ)) atTop atTop ∧
      Tendsto (fun j => bufferWeight c C.bands ((j+tail)+C.shift)/(L j : ℝ)^(d-2)) atTop atTop ∧
      Tendsto (fun j => Real.log (L j : ℝ)/(((j+tail)+C.shift : ℕ) : ℝ)) atTop (𝓝 0) ∧
      let Q := fun j => C.physicalAssignment hd hE hF.measurableSet hFE hGF hC0
        (j+tail) (hA j) (δ j) (hδ j)
      let S := fun j => (Q j).system (coarseMesh_le_one _) hz (L j) (hL j)
      let K := fun j => (S j).attractor
      ∃ hcap : ∀ j,newtonianCapacityOn d (K j)≠0,
        Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E)) ∧
        Tendsto (fun j => canonicalEquilibriumProbability d hd (K j) ((S j).attractor_compact) (hcap j))
          atTop (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) ∧
        Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j) ((S j).attractor_compact))
          atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) ∧
        let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
        ∃ j0 : ℕ,
          let A := fun j => physicalMatchingEvent (C.stage ((j+j0)+tail)) F (L (j+j0))
            ((by norm_num : (2 : NNReal) ≤ 4).trans (hL (j+j0))) (K (j+j0))
          let Hn := fun j => brownianHitEvent d (K (j+j0))ᶜ
            (⋃ i : Fin C.bands,(C.stage ((j+j0)+tail)).finePieceUnion i (L (j+j0))
              ((by norm_num : (2 : NNReal) ≤ 4).trans (hL (j+j0))) (K (j+j0)))
          Tendsto (fun j => ν (brownianHitEvent d Eᶜ F\A j)+ν (Hn j\A j)) atTop (𝓝 0) ∧
          Tendsto (fun j => ν (A j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F))) ∧
          Tendsto (fun j => ν (Hn j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F)))

set_option backward.isDefEq.respectTransparency false in
 theorem CertifiedApproximationSequence.exists_actual_matched_capacitary_approximation
    {d C0 : ℕ} [NeZero d] (hd : 3 ≤ d)
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFE : F⊆E)
    (hFmass : (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d)) F≠0)
    (c η : ℝ) (hc : 0 < c) (G : ℕ → Set (GridSpace d)) (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0)
    (C : CertifiedApproximationSequence d
      (ProbabilityTheory.cond (canonicalEquilibriumProbability d hd E hE hcapE) F) E F c G C0 η) :
    HasMatchedPhysicalCapacitaryApproximation hd E F hE hcapE hz hF hFE c η G hGF hC0 C := by
  obtain ⟨δ0,hδpos,hδanti,hδzero,hRatio,hMesh,hErr,_hFErr⟩ :=
    exists_brownian_coarse_oscillation_delta d (by omega) E hE.isClosed F
  let δ := fun j : ℕ => δ0 (j+C.shift)
  have hδzero' : Tendsto δ atTop (𝓝 0) := hδzero.comp (tendsto_add_atTop_nat C.shift)
  have hMesh' : ∀ᶠ j in atTop,4*(coarseMesh (j+C.shift) : ℝ) ≤ δ j :=
    (tendsto_add_atTop_nat C.shift).eventually hMesh
  obtain ⟨j0,hATail,hδTail,hApprox⟩ := C.exists_actual_capacitary_approximation hd E F hE hcapE hz
    hF hFE hFmass c η hc G hGF hC0 δ hδzero' hMesh'
  rcases hApprox with ⟨L,hL,hMono,hLtop,hLocal,hWL,hLog,hLog2,n1,hcap,hCap,hProb,hCharge⟩
  dsimp only at hcap hCap hProb hCharge
  let tail := n1+j0
  let δn := fun j : ℕ => δ0 ((j+tail)+C.shift)
  let Ln := fun j : ℕ => L (j+n1)
  have hAn (j : ℕ) : 5 ≤ (2 : ℝ)^(bufferWeight c C.bands ((j+tail)+C.shift)/capacityWeightBound d) := by
    simpa only [tail,Nat.add_assoc] using hATail (j+n1)
  have hδn (j : ℕ) : 4*(coarseMesh ((j+tail)+C.shift) : ℝ) ≤ δn j := by
    simpa only [δn,δ,tail,Nat.add_assoc] using hδTail (j+n1)
  have hLn (j : ℕ) : (4 : NNReal) ≤ Ln j := hL (j+n1)
  let Q := fun j => C.physicalAssignment hd hE hF.measurableSet hFE hGF hC0
    (j+tail) (hAn j) (δn j) (hδn j)
  let S := fun j => (Q j).system (coarseMesh_le_one _) hz (Ln j) (hLn j)
  let K := fun j => (S j).attractor
  let Qo := fun j => C.physicalAssignment hd hE hF.measurableSet hFE hGF hC0
    ((j+n1)+j0) (hATail (j+n1)) (δ ((j+n1)+j0)) (hδTail (j+n1))
  let So := fun j => (Qo j).system (coarseMesh_le_one _) hz (Ln j) (hLn j)
  let Ko := fun j => (So j).attractor
  have hEqK (j : ℕ) : K j=Ko j :=
    C.physicalAssignment_attractor_congr hd hE hF.measurableSet hFE hGF hC0 hz
      (j+tail) ((j+n1)+j0) (by dsimp only [tail];omega)
      (δn j) (δ ((j+n1)+j0)) (by dsimp only [δn,δ,tail];congr 1 <;> omega)
      (hAn j) (hATail (j+n1)) (hδn j) (hδTail (j+n1)) (Ln j) (hLn j)
  have hcapn (j : ℕ) : newtonianCapacityOn d (K j)≠0 := by
    rw [hEqK j]
    exact hcap j
  have hCapn : Tendsto (fun j => newtonianCapacityOn d (K j)) atTop (𝓝 (newtonianCapacityOn d E)) :=
    hCap.congr' (Eventually.of_forall (fun j => (congrArg (newtonianCapacityOn d) (hEqK j)).symm))
  have hProbn : Tendsto (fun j => canonicalEquilibriumProbability d hd (K j)
      ((S j).attractor_compact) (hcapn j)) atTop
      (𝓝 (canonicalEquilibriumProbability d hd E hE hcapE)) :=
    hProb.congr' (Eventually.of_forall (fun j =>
      (canonicalEquilibriumProbability_eq_of_set_eq d hd (K j) (Ko j)
        ((S j).attractor_compact) ((So j).attractor_compact) (hcapn j) (hcap j) (hEqK j)).symm))
  have hChargen : Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j)
      ((S j).attractor_compact)) atTop (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE)) :=
    hCharge.congr' (Eventually.of_forall (fun j =>
      (canonicalCapacitaryFiniteMeasure_eq_of_set_eq d hd (K j) (Ko j)
        ((S j).attractor_compact) ((So j).attractor_compact) (hEqK j)).symm))
  have hWLn : Tendsto (fun j => bufferWeight c C.bands ((j+tail)+C.shift)/(Ln j : ℝ)^(d-2))
      atTop atTop := by
    simpa only [Ln,tail,Nat.add_assoc,Function.comp_def] using hWL.comp (tendsto_add_atTop_nat n1)
  have hLogTail := hLog.comp (tendsto_add_atTop_nat n1)
  have hLogn : Tendsto (fun j => Real.log (Ln j : ℝ)/(((j+tail)+C.shift : ℕ) : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLogTail
    · apply Eventually.of_forall
      intro j
      have hOne : (1 : ℝ) ≤ Ln j := by
        have hh : (4 : ℝ) ≤ Ln j := by exact_mod_cast hLn j
        linarith only [hh]
      exact div_nonneg (Real.log_nonneg hOne) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with j hj
      have hOne : (1 : ℝ) ≤ Ln j := by
        have hh : (4 : ℝ) ≤ Ln j := by exact_mod_cast hLn j
        linarith only [hh]
      have hSmallPos : (0 : ℝ) < ((j+n1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j+n1)
      have hDen : (((j+n1 : ℕ) : ℝ)) ≤ (((j+tail)+C.shift : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp only [tail];omega : j+n1 ≤ (j+tail)+C.shift)
      exact div_le_div_of_nonneg_left (Real.log_nonneg hOne) hSmallPos hDen
  have hst : Tendsto (fun j : ℕ => (j+tail)+C.shift) atTop atTop :=
    (tendsto_add_atTop_nat C.shift).comp (tendsto_add_atTop_nat tail)
  have hOscn : Tendsto (fun j =>
      brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
        (hitIntervalOscillationEvent E (coarseMesh ((j+tail)+C.shift) : ℝ) (δn j/2)))
      atTop (𝓝 0) := hErr.comp hst
  refine ⟨tail,δn,Ln,hAn,hδn,hLn,(fun j => hδpos _),?_,hδzero.comp hst,
    ?_,?_,hWLn,hLogn,?_⟩
  · intro i j hij
    exact hδanti (Nat.add_le_add_right (Nat.add_le_add_right hij tail) C.shift)
  · exact hMono.comp (fun i j hij => Nat.add_le_add_right hij n1)
  · exact hLtop.comp (tendsto_add_atTop_nat n1)
  · refine ⟨hcapn,hCapn,hProbn,hChargen,?_⟩
    exact C.brownian_matching_on_valid_tail hd E F hE hcapE hz hF hFE hFmass c η hc G hGF hC0
      tail δn hAn hδn hOscn Ln hLn hWLn hcapn hCapn hChargen

end HarmonicMeasure.Approximation

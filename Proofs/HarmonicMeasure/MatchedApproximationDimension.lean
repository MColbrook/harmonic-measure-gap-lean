module

public import HarmonicMeasure.NormalizedApproximationData
public import HarmonicMeasure.CertifiedPhysicalIndex
public import HarmonicMeasure.PhysicalEntropyEventData
public import HarmonicMeasure.SphereSourceGrowth
public import HarmonicMeasure.SphereHitRealLimits
public import EventSpatialDimensionLimit
public import MeshUniformPrefix
public import MeshExpandedBallGeometry

@[expose] public section


/-! Genuine normalized dimensional approximation: actual constructed Brownian
matching events and literal dyadic physical labels supply the finite entropy
consumer. Its true ergodic companion construction then gives exact dimensions
and the lower dimension estimate. The canonical comparison is discharged by
the genuine uniform dimensional near-one theorem on actual mesh systems. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
open MarkovProcess HarmonicMeasure.Heat HarmonicMeasure.WitnessEntropy
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000

set_option backward.isDefEq.respectTransparency false in
 theorem CertifiedApproximationSequence.exists_normalized_dimensional_approximation
    {d C0 : ℕ} [NeZero d] (hd : 3 ≤ d)
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hcapE : newtonianCapacityOn d E≠0)
    (hz : ∀ x∈E,‖x‖ ≤ (1/4 : ℝ)) (hF : IsCompact F) (hFE : F⊆E)
    (hFmass : (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d)) F≠0)
    (s Cg : ℝ) (hs : 0 ≤ s) (hCg : 0 < Cg)
    (hGrowth : ∀ x r,0 < r →
      (canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d)).real (F∩Metric.ball x r)
        ≤ Cg*r^s)
    (c η : ℝ) (hc : 0 < c) (hη : 0 ≤ η) (G : ℕ → Set (GridSpace d))
    (hGF : ∀ n,G n⊆F) (hC0 : 1 ≤ C0)
    (C : CertifiedApproximationSequence d
      (ProbabilityTheory.cond (canonicalEquilibriumProbability d hd E hE hcapE) F) E F c G C0 η) :
    Nonempty (NormalizedDimensionalApproximation d hd E hE hcapE s
      (4*s*η/(canonicalEquilibriumProbability d hd E hE hcapE : Measure (GridSpace d)).real F)) := by
  let μE := canonicalEquilibriumProbability d hd E hE hcapE
  let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
  have hEB : E⊆Metric.ball 0 (2 : ℝ) := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right]
    exact (hz x hx).trans_lt (by norm_num)
  obtain ⟨B,hB,hSourceBound⟩ := exists_sphere_restricted_growth_constant d hd E hE hEB hcapE
    F hF.measurableSet Cg s hCg hGrowth
  have hMatched := C.exists_actual_matched_capacitary_approximation hd E F hE hcapE hz hF hFE
    hFmass c η hc G hGF hC0
  rcases hMatched with ⟨tail,δ,L,hA,hδ,hL,hδpos,hδanti,hδzero,hMono,hLtop,hWL,hSlow,
    hcap,hCap,hProb,hCharge,j0,hMatch,hMass,hFine⟩
  dsimp only at hcap hCap hProb hCharge hMatch hMass hFine
  let Q0 := fun j => C.physicalAssignment hd hE hF.measurableSet hFE hGF hC0
    (j+tail) (hA j) (δ j) (hδ j)
  let S0 := fun j => (Q0 j).system (coarseMesh_le_one _) hz (L j) (hL j)
  let K0 := fun j => (S0 j).attractor
  obtain ⟨T,hT4,hUniform⟩ := exists_mesh_canonical_uniform_prefix_comparison d hd
  obtain ⟨j1,hThreshold⟩ := eventually_atTop.mp (hLtop.eventually_ge_atTop T)
  let t := fun j : ℕ => (j+j1)+j0
  have ht : Tendsto t atTop atTop :=
    (tendsto_add_atTop_nat j0).comp (tendsto_add_atTop_nat j1)
  let st := fun j => (t j+tail)+C.shift
  have hst : Tendsto st atTop atTop :=
    ((tendsto_add_atTop_nat C.shift).comp (tendsto_add_atTop_nat tail)).comp ht
  let Qn := fun j => Q0 (t j)
  let Sn := fun j => S0 (t j)
  let Kn := fun j => K0 (t j)
  let Ln := fun j => L (t j)
  let hLn := fun j => hL (t j)
  let μn := fun j => (canonicalEquilibriumProbability d hd (Kn j) (Sn j).attractor_compact (hcap (t j)) :
    Measure (GridSpace d))
  let An := fun j => physicalMatchingEvent (C.stage (t j+tail)) F (Ln j)
    ((by norm_num : (2 : NNReal) ≤ 4).trans (hLn j)) (Kn j)
  let Htotal := fun j => {ω : ContinuousPath (GridSpace d) | ContinuousPath.exitTime (Kn j)ᶜ ω < ⊤}
  let Jn := fun j => selfSimilarFirstPieceEvent (Sn j)
  letI : ∀ j,IsProbabilityMeasure (μn j) := fun j => inferInstance
  have hKB (j : ℕ) : Kn j⊆Metric.ball 0 (2 : ℝ) :=
    ((Qn j).attractor_subset_halfBall (coarseMesh_le_one _) hz (Ln j) (hLn j)).trans
      (Metric.ball_subset_ball (by norm_num))
  have hSpatial (j : ℕ) : (Sn j).SpatialPrefixComparison (μn j) (1/2) (3/2) :=
    hUniform (Ln j) (hThreshold (t j) (by dsimp only [t];omega)) (Fin (Qn j).card)
      (Qn j).centre (Qn j).mesh (Qn j).mesh_ne_zero
      (fun a => ((Qn j).mesh_le a).trans (coarseMesh_le_one _))
      (fun a => hz _ ((Qn j).centre_mem a)) (Qn j).separated (hLn j) (hcap (t j))
  have hIndices (j : ℕ) := C.physicalAssignment_index_identity hd hE hF.measurableSet hFE hGF hC0
    (t j+tail) (hA (t j)) (δ (t j)) (hδ (t j))
  choose e hIds using hIndices
  have hFiniteData (j : ℕ) := exists_physical_entropy_event_data (C.stage (t j+tail)) hd hE
    (C.admissible (t j+tail)).2.2 F _ hF.measurableSet (δ (t j)) (Qn j) hz (Ln j) (hLn j)
    (e j) (fun a => (hIds j a).1) (fun a => (hIds j a).2) C0
    (by simpa only [one_mul] using Nat.mul_le_mul_right (st j) hC0) le_rfl
    (C.bandwidth_bound (st j)).1 η (C.bandwidth_bound (st j)).2 B s hSourceBound
  choose fine level scale hData using hFiniteData
  have hAmeas (j : ℕ) : MeasurableSet (An j) := (hData j).1
  have hFineUnion (j : ℕ) : (⋃ a∈fine j,Jn j a)=brownianHitEvent d (Kn j)ᶜ
      (⋃ i : Fin C.bands,(C.stage (t j+tail)).finePieceUnion i (Ln j)
        ((by norm_num : (2 : NNReal) ≤ 4).trans (hLn j)) (Kn j)) := (hData j).2.1
  have hAF (j : ℕ) : An j⊆⋃ a∈fine j,Jn j a := (hData j).2.2.1
  have hLevel (j : ℕ) : ∀ a∈fine j,(st j : ℝ) ≤ level j a ∧ level j a ≤ (C0 : ℝ)*(st j : ℝ) :=
    (hData j).2.2.2.1
  have hFineMesh (j : ℕ) : ∀ a∈fine j,((Qn j).mesh a : ℝ)=(2 : ℝ)^(-level j a) :=
    (hData j).2.2.2.2.1
  have hCoarseMesh (j : ℕ) : ∀ a∉fine j,((Qn j).mesh a : ℝ)=(2 : ℝ)^(-Real.sqrt (st j : ℝ)) :=
    (hData j).2.2.2.2.2.1
  have hScale (j : ℕ) : ∀ a∈fine j,0 < scale j a := (hData j).2.2.2.2.2.2.1
  have hNum (j : ℕ) : ∀ a∈fine j,ν.real (An j∩Jn j a) ≤ B*(scale j a)^s :=
    (hData j).2.2.2.2.2.2.2.1
  have hBand (j : ℕ) : ∀ a∈fine j,scale j a/((Qn j).mesh a : ℝ) ≤ (2 : ℝ)^(η*(st j : ℝ)+2) :=
    (hData j).2.2.2.2.2.2.2.2
  let mass0 := ν.real (brownianHitEvent d Eᶜ F)
  let den0 := (newtonianSphereLevel d 2*newtonianCapacityOn d E).toReal
  obtain ⟨hMass0,hDen0,hSourceRatio⟩ := sphere_source_real_hit_data d hd E hE hEB hcapE F hF.measurableSet hFmass
  have hMassENN : Tendsto (fun j => ν (An j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F))) :=
    hMass.comp (tendsto_add_atTop_nat j1)
  have hMassReal : Tendsto (fun j => ν.real (An j)) atTop (𝓝 mass0) := by
    simpa only [mass0,Measure.real,Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top ν (brownianHitEvent d Eᶜ F))).comp hMassENN
  have hErrorENN : Tendsto (fun j => ν ((⋃ a∈fine j,Jn j a)\An j)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hMatch.comp (tendsto_add_atTop_nat j1)) (Eventually.of_forall (fun _ => bot_le))
    apply Eventually.of_forall
    intro j
    rw [hFineUnion j]
    exact le_add_left le_rfl
  have hErrorReal : Tendsto (fun j => ν.real ((⋃ a∈fine j,Jn j a)\An j)) atTop (𝓝 0) := by
    simpa only [Measure.real,ENNReal.toReal_zero,Function.comp_def] using
      (ENNReal.tendsto_toReal (by simp : (0 : ENNReal)≠⊤)).comp hErrorENN
  have hDenReal : Tendsto (fun j => ν.real (Htotal j)) atTop (𝓝 den0) :=
    tendsto_sphere_real_finite_hit_mass_of_capacity_tendsto d hd E hE hcapE Kn
      (fun j => (Sn j).attractor_compact) hKB (hCap.comp ht)
  have hWeights (j : ℕ) (a : Fin (Qn j).card) :
      normalizedEventPieceWeights ν (Jn j) (Htotal j) a=
        (μn j ((Sn j).maps a '' (Sn j).attractor)).toReal := by
    simpa only [normalizedEventPieceWeights,Measure.real] using
      selfSimilarFirstPiece_real_normalized_weight hd (Sn j) (hKB j) (hcap (t j)) a
  have hRatio (j : ℕ) (a : Fin (Qn j).card) :
      (Dilation.ratio ((Sn j).maps a) : ℝ)=((Qn j).mesh a : ℝ)/(Ln j : ℝ) := by
    change (Dilation.ratio (((Qn j).system (coarseMesh_le_one _) hz (Ln j) (hLn j)).maps a) : ℝ)=_
    simp only [FiniteMeshAssignment.system,meshAffineSystem_ratio,NNReal.coe_div]
  have hSlowNew : Tendsto (fun j => Real.log (Ln j : ℝ)/(st j : ℝ)) atTop (𝓝 0) := hSlow.comp ht
  obtain ⟨dim,hDim,hLower⟩ := exists_actual_spatial_dimension_lower_of_event_witnesses Sn μn
    (fun j => canonicalEquilibriumProbability_carried d hd (Kn j) (Sn j).attractor_compact (hcap (t j)))
    hSpatial (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 3/2)
    ν Jn Htotal An fine
    (fun j a => measurableSet_selfSimilarFirstPieceEvent (Sn j) a) hAmeas
    (fun j => selfSimilarFirstPieceEvents_pairwise_disjoint (Sn j))
    (fun j => selfSimilarFirstPieceEvents_union (Sn j)) hAF hWeights mass0 den0 hMass0 hDen0
    hMassReal hDenReal hErrorReal (fun j a => ((Qn j).mesh a : ℝ)) scale level
    (fun j => (st j : ℝ)) (fun j => (Ln j : ℝ)) s B (C0 : ℝ) η hs hB (Nat.cast_nonneg _) hη
    (tendsto_natCast_atTop_atTop.comp hst) (Eventually.of_forall (fun _ => Nat.cast_nonneg _))
    (Eventually.of_forall hLevel) (Eventually.of_forall hFineMesh) (Eventually.of_forall hCoarseMesh)
    (Eventually.of_forall hScale) (Eventually.of_forall hNum) (Eventually.of_forall hBand)
    (Eventually.of_forall (fun j => by
      have hh : (4 : ℝ) ≤ Ln j := by exact_mod_cast hLn j
      linarith only [hh])) (Eventually.of_forall hRatio) hSlowNew
  have hFpositive : 0 < (μE : Measure (GridSpace d)).real F :=
    ENNReal.toReal_pos hFmass (measure_ne_top _ _)
  have hSourceRatio' : mass0/den0=(μE : Measure (GridSpace d)).real F := hSourceRatio
  have hLossEq : (s*η)/((1/2)*(mass0/den0)/2)=4*s*η/(μE : Measure (GridSpace d)).real F := by
    rw [hSourceRatio']
    field_simp
    <;> ring
  have hEnergy : Tendsto (fun j => newtonianEnergy d (μn j)) atTop
      (𝓝 (newtonianEnergy d (μE : Measure (GridSpace d)))) := by
    have hi := tendsto_inv_iff.2 (hCap.comp ht)
    simpa only [μn,μE,canonicalEquilibriumProbability_energy,Function.comp_def] using hi
  refine ⟨{
    card := fun j => (Qn j).card
    system := Sn
    stage := st
    stage_tendsto := hst
    L := Ln
    four_le := hLn
    L_monotone := hMono.comp (fun i j hij =>
      Nat.add_le_add_right (Nat.add_le_add_right hij j1) j0)
    L_tendsto := hLtop.comp ht
    L_slow := hSlowNew
    half_ball := fun j => (Qn j).attractor_subset_halfBall (coarseMesh_le_one _) hz (Ln j) (hLn j)
    homotheties := ?_
    near_source := fun j => (Qn j).attractor_subset_cthickening (coarseMesh_le_one _) hz (Ln j) (hLn j)
    expanded_ball_geometry := ?_
    nonpolar := fun j => hcap (t j)
    capacity_tendsto := hCap.comp ht
    probability_tendsto := hProb.comp ht
    charge_tendsto := hCharge.comp ht
    energy_tendsto := hEnergy
    dimension := dim
    exact_dimension := hDim
    dimension_lower := ?_
  }⟩
  · intro j a x
    simp only [Sn,S0,FiniteMeshAssignment.system,meshAffineSystem,affineSystem,
      affineDilation_apply,affineDilation_ratio,smul_zero,add_zero]
  · intro j A hAnonneg hAScale
    exact meshAffineSystem_expanded_balls (Qn j).centre (Qn j).mesh (Qn j).mesh_ne_zero
      (fun a => ((Qn j).mesh_le a).trans (coarseMesh_le_one _))
      (fun a => hz _ ((Qn j).centre_mem a)) (Qn j).separated (Ln j) (hLn j) A hAnonneg hAScale
  · intro ε hε
    simpa only [hLossEq] using hLower ε hε

end HarmonicMeasure.Approximation

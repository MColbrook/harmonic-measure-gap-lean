module

public import HarmonicMeasure.PhysicalMatchingBound
public import HarmonicMeasure.PhysicalMatchingMeasurable
public import HarmonicMeasure.SphereMovingMass
public import HarmonicMeasure.MatchingMassLimits
public import HarmonicMeasure.CrossingExponentialLimits

@[expose] public section


/-! Actual two-sided Brownian matching from physical certificates and the
previously constructed source-loss/coarse-loss/energy convergence controls.
No class or global matching probability is a hypothesis. The final certified
sequence specialization is separate, so the remaining construction inputs are
visible in this general assembly theorem. -/
noncomputable section
open Filter Set Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Potential HarmonicMeasure.Reduction HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Heat
open MarkovProcess
set_option maxHeartbeats 600000

theorem physicalMatchingEvent_two_sided_errors_tendsto_zero
    (d J : ℕ) (hd : 3 ≤ d) (μ : Measure (GridSpace d))
    (E F : Set (GridSpace d)) (hE : IsCompact E) (hF : IsCompact F)
    (hEB : E⊆Metric.ball 0 (2 : ℝ))
    (n M bw N : ℕ → ℕ) (G : ℕ → Set (GridSpace d)) (w : ℕ → ℝ)
    (C : ∀ j,PhysicalCapacityCertificate d μ E (G j) (n j) (M j) (bw j) J (N j) (w j))
    (hDw : ∀ j,capacityWeightBound d ≤ w j)
    (hBig : ∀ j,5 ≤ (2 : ℝ)^(w j/capacityWeightBound d))
    (hGF : ∀ j,G j⊆F) (hN : Tendsto n atTop atTop)
    (δ : ℕ → ℝ) (k L : ℕ → NNReal) (hk : ∀ j,k j≠0)
    (hL : ∀ j,(2 : NNReal) ≤ L j)
    (hnk : ∀ j,dyadicRadius (n j) ≤ (k j : ℝ)) (hδ : ∀ j,4*(k j : ℝ) ≤ δ j)
    (K : ℕ → Set (GridSpace d)) (hK : ∀ j,IsCompact (K j))
    (hKball : ∀ j,K j⊆Metric.closedBall 0 (1/2 : ℝ))
    (hFixed : ∀ j,(C j).allPieceUnion F (δ j) (k j) (hk j) (L j) (hL j) (K j)=K j)
    (β : ℕ → ProbabilityMeasure (GridSpace d))
    (hβK : ∀ j,(β j : Measure (GridSpace d)) (K j)ᶜ=0)
    (B : NNReal) (hβE : ∀ j,rieszEnergy (d-2) (β j : Measure (GridSpace d)) ≤ (B : ENNReal))
    (hW : Tendsto w atTop atTop)
    (hWL : Tendsto (fun j => w j/(L j : ℝ)^(d-2)) atTop atTop)
    (hWeak : Tendsto (fun j => canonicalCapacitaryFiniteMeasure d hd (K j) (hK j)) atTop
      (𝓝 (canonicalCapacitaryFiniteMeasure d hd E hE))) :
    let ν := brownianPathLaw d (translatedUniformSphereMeasure d (by omega) 0 2)
    let A := fun j => physicalMatchingEvent (C j) F (L j) (hL j) (K j)
    let Hn := fun j => brownianHitEvent d (K j)ᶜ (⋃ i : Fin J,(C j).finePieceUnion i (L j) (hL j) (K j))
    let Coarse := fun j => ⋃ v : coarseSites E F (δ j) (k j),
      affineDilation (v : GridSpace d) (k j/L j)
        (div_ne_zero (hk j) (ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : NNReal) < 2) (hL j)))) '' K j
    Tendsto (fun j => ν (brownianHitEvent d Eᶜ (F\bufferTrim J F (C j).inner (C j).outer))) atTop (𝓝 0) →
    Tendsto (fun j => ν (coarseLandingBeforeSourceEvent d E F (K j) (Coarse j))) atTop (𝓝 0) →
      Tendsto (fun j => ν (brownianHitEvent d Eᶜ F\A j)+ν (Hn j\A j)) atTop (𝓝 0) ∧
      Tendsto (fun j => ν (A j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F))) ∧
      Tendsto (fun j => ν (Hn j)) atTop (𝓝 (ν (brownianHitEvent d Eᶜ F))) := by
  intro ν A Hn Coarse hLoss hCoarse
  let D := capacityWeightBound d
  let p := fun j => ENNReal.ofReal (Real.exp (-(dyadicPieceCrossingConstant d B/(L j : ℝ)^(d-2))*
    ((w j-12*D)/2)))
  let q := fun j => ENNReal.ofReal (Real.exp (-dyadicSourceCrossingConstant d*((w j-14*D)/2)))
  have hPReal := tendsto_endpoint_loss_exponential_zero (dyadicPieceCrossingConstant d B) D
    (dyadicPieceCrossingConstant_pos d hd B) (capacityWeightBound_pos d hd).le
    (fun j => (L j : ℝ)^(d-2)) w
    (Eventually.of_forall (fun j => one_le_pow₀ (by
      have hh : (2 : ℝ) ≤ L j := by exact_mod_cast hL j
      linarith only [hh]))) hWL
  have hP : Tendsto p atTop (𝓝 0) := by
    simpa only [p,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hPReal
  have hQRealBase := tendsto_endpoint_loss_exponential_zero (dyadicSourceCrossingConstant d)
    (7*D/6) (dyadicSourceCrossingConstant_pos d hd) (by
      have : 0 < D := capacityWeightBound_pos d hd
      positivity) (fun _ => 1) w (Eventually.of_forall (fun _ => le_rfl))
      (by simpa only [div_one] using hW)
  have hQReal : Tendsto (fun j => Real.exp (-dyadicSourceCrossingConstant d*((w j-14*D)/2)))
      atTop (𝓝 0) := by
    convert hQRealBase using 1
    funext j
    congr 1
    ring
  have hQ : Tendsto q atTop (𝓝 0) := by
    simpa only [q,ENNReal.ofReal_zero,Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hQReal
  have hErrors : Tendsto (fun j => (J : ENNReal)*(p j+q j)) atTop (𝓝 0) := by
    have he := ENNReal.Tendsto.const_mul (hP.add hQ)
      (Or.inr (by simp : (J : ENNReal)≠⊤))
    simpa only [add_zero,mul_zero] using he
  have hSourceError : Tendsto (fun j => ν (brownianHitEvent d Eᶜ F\A j)) atTop (𝓝 0) := by
    have hUpper := (hLoss.add hCoarse).add hErrors
    simp only [add_zero] at hUpper
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall (fun _ => bot_le))
    exact Eventually.of_forall (fun j => physicalMatchingEvent_source_failure_measure_le
      (C j) hd hE (hDw j) (hBig j) F hF.measurableSet (δ j) (k j) (L j) (hk j) (hL j)
      (hnk j) (hδ j) (K j) (hK j) (hKball j) (hFixed j) (β j) (hβK j) B (hβE j) _)
  have hDyadic : Tendsto dyadicRadius atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
  have hFineCompact (j : ℕ) : IsCompact (⋃ i : Fin J,(C j).finePieceUnion i (L j) (hL j) (K j)) :=
    isCompact_iUnion (fun i => ((C j).finePieceUnion_properties hd hE (hDw j) (hBig j)
      i (L j) (hL j) (K j) (hK j) (hKball j)).1)
  have hTargetUpper : limsup (fun j => ν (Hn j)) atTop ≤ ν (brownianHitEvent d Eᶜ F) :=
    limsup_sphere_hitEvent_le_of_shrinking_neighbourhoods d hd E hE hEB F hF.isClosed K hK
      (fun j => (hKball j).trans (Metric.closedBall_subset_ball (by norm_num))) hWeak
      (fun j => ⋃ i : Fin J,(C j).finePieceUnion i (L j) (hL j) (K j))
      (fun j => (hFineCompact j).measurableSet) (fun j => dyadicRadius (n j)) (hDyadic.comp hN)
      (Eventually.of_forall (fun j => fine_piece_union_subset_source_neighbourhood (C j) hd hE
        (hDw j) (hBig j) F (hGF j) (L j) (hL j) (K j) (hK j) (hKball j)))
  have hLimits := matching_mass_limits_of_source_error ν (brownianHitEvent d Eᶜ F) Hn A
    (fun j => measurableSet_physicalMatchingEvent (C j) hd hE (hDw j) F hF.measurableSet
      (L j) (hL j) (K j) (hK j))
    (fun j => physicalMatchingEvent_subset_source (C j) F (L j) (hL j) (K j))
    (fun j => physicalMatchingEvent_subset_fine (C j) F (L j) (hL j) (K j))
    hSourceError hTargetUpper
  exact ⟨hLimits.2.2.2,hLimits.1,hLimits.2.1⟩

end HarmonicMeasure.Heat

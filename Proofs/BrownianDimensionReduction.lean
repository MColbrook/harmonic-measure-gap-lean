module

public import HarmonicMeasureAnalytic.DimensionSupremum
public import HarmonicMeasure.MeasureLocalization
public import BrownianHittingProbability
public import NewtonianCanonical

@[expose] public section


/-! Logical measure/dimension composition in manuscript Lemma2.1, with its
remaining analytic input explicitly visible. The exterior first-hit absolute
continuity premise is not asserted proved here. Pathwise domination, actual
positive compact localization and nonpolarity are genuinely derived. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction HarmonicMeasure.Potential
open scoped Topology ENNReal NNReal
namespace HarmonicMeasure.Heat

theorem compact_capacity_ne_zero_of_nonzero_brownian_hit (d : ℕ) (hd : 3≤d)
    (F : Set (Ambient d)) (hF : IsCompact F) (x : Ambient d) (hx : x∉F)
    (hHit : brownianExitLaw d Fᶜ hF.isClosed.isOpen_compl x≠0) : newtonianCapacityOn d F≠0 := by
  intro hCap
  obtain ⟨g,_hfinite,_hregular,_hcarrier,_hmassEnergy,hmassCap,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd F hF
  have hZero : canonicalCapacitaryMeasure d hd F hF=0 :=
    Measure.measure_univ_eq_zero.mp (hmassCap.trans hCap)
  have he := brownianExitLaw_mass_eq_canonical_potential d hd F hF hx
  simp only [hZero,newtonianPotential,lintegral_zero_measure] at he
  exact hHit (Measure.measure_univ_eq_zero.mp he)

end HarmonicMeasure.Heat
namespace HarmonicMeasure.Analytic

theorem dimensionSup_le_of_compact_hitting_ac (d : ℕ) (hd : 3≤d) (s : ℝ) (hs : 0≤s)
    (hCompact : ∀ (F : Set (Euclidean d)) (hF : IsCompact F),newtonianCapacityOn d F≠0 →
      upperHausdorffDim (canonicalCapacitaryMeasure d hd F hF)≤ENNReal.ofReal s)
    (hHitAC : ∀ (F : Set (Euclidean d)) (hF : IsCompact F) (x c : Euclidean d) (r : ℝ),
      F⊆Metric.closedBall c r → x∉Metric.closedBall c r → 0<r → newtonianCapacityOn d F≠0 →
      HarmonicMeasure.Heat.brownianExitLaw d Fᶜ hF.isClosed.isOpen_compl x ≪
        canonicalCapacitaryMeasure d hd F hF) : dimensionSup d≤s := by
  apply dimensionSup_le_of_forall hs
  intro U x hx _hMeasure
  have hBound : upperHausdorffDim (harmonicMeasure U.carrier U.isOpen x)≤ENNReal.ofReal s := by
    let μ := harmonicMeasure U.carrier U.isOpen x
    by_contra hn
    have hDim : ENNReal.ofReal s<upperHausdorffDim μ := lt_of_not_ge hn
    obtain ⟨t,hst,htDim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hDim
    have ht0 : 0<(t : ℝ) := by exact_mod_cast (lt_of_le_of_lt (by positivity : (0 : ℝ≥0∞)≤ENNReal.ofReal s) hst)
    have hxBoundary : x∉frontier U.carrier := by
      apply (mem_interior_iff_notMem_frontier hx).mp
      rwa [U.isOpen.interior_eq]
    obtain ⟨F,c,r,hF,hFS,hFM,hFball,hxball,hr,hTransfer⟩ :=
      exists_compact_localization_dimension_transfer μ t ht0 htDim (frontier U.carrier)
        isClosed_frontier.measurableSet (harmonicMeasure_carried_by_frontier U.carrier U.isOpen hx) x hxBoundary
    have hFU : F⊆U.carrierᶜ := by
      intro y hy hyU
      have hyInt : y∈interior U.carrier := by rwa [U.isOpen.interior_eq]
      exact Set.disjoint_left.mp disjoint_interior_frontier hyInt (hFS hy)
    have hDom := harmonicMeasure_restrict_le_hit U.carrier F U.isOpen hF.isClosed hFU x
    have hHitNonzero : harmonicMeasure Fᶜ hF.isClosed.isOpen_compl x≠0 := by
      intro hz
      have hZero : μ.restrict F=0 := le_antisymm (hz ▸ hDom) bot_le
      exact hFM (Measure.restrict_eq_zero.mp hZero)
    have hxF : x∉F := fun h => hxball (hFball h)
    have hCap : newtonianCapacityOn d F≠0 :=
      HarmonicMeasure.Heat.compact_capacity_ne_zero_of_nonzero_brownian_hit d hd F hF x hxF hHitNonzero
    have hRestrAC : μ.restrict F ≪ canonicalCapacitaryMeasure d hd F hF :=
      hDom.absolutelyContinuous.trans (hHitAC F hF x c r hFball hxball hr hCap)
    exact not_lt_of_ge ((hTransfer _ hRestrAC).trans (hCompact F hF hCap)) hst
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  simpa only [ENNReal.toReal_ofReal hs] using hReal

end HarmonicMeasure.Analytic

module

public import CapacitaryGrowthExponent
public import HarmonicMeasure.MeasureGrowthExtraction
public import PotentialGrowth

@[expose] public section


/-! Compact-equilibrium dimension bound underlying Theorem1.1. The source
measure is the literal canonical capacitary charge; the positive compact
contact/growth set is extracted from its actual Borel full carrier. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_upperHausdorffDim_le (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K) :
    upperHausdorffDim (canonicalCapacitaryMeasure d hd K hK)≤ENNReal.ofReal ((d : ℝ)-2/3) := by
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,hregular,hcarrier,_hmassEnergy,_hmassCap,_hmassVar,_hU,
    _hEnergy,hAE,_hpolar,_hIfinite,_hUlp,_hg,_hgi,_hloc,_hw,_hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  letI : μ.Regular := hregular
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hb0 : 0≤(d : ℝ)-2/3 := by linarith
  let b : ℝ≥0 := ⟨(d : ℝ)-2/3,hb0⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hb0]
  change upperHausdorffDim μ≤(b : ℝ≥0∞)
  by_contra hn
  have hBDim : (b : ℝ≥0∞)<upperHausdorffDim μ := lt_of_not_ge hn
  obtain ⟨s,hbs,hsDim⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hBDim
  have hsThreshold : (d : ℝ)-2/3<(s : ℝ) := by exact_mod_cast hbs
  have hsLower : (d : ℝ)-1<(s : ℝ) := by linarith
  have hsUpper : (s : ℝ)<d := by
    exact_mod_cast hsDim.trans_le (upperHausdorffDim_euclidean_le d μ)
  let S : Set (Ambient d) := K∩{x | newtonianPotential d μ x=1}
  have hS : MeasurableSet S := hK.measurableSet.inter
    (measurableSet_eq_fun (HarmonicMeasure.Potential.newtonianPotential_measurable d μ) measurable_const)
  have hFull : μ Sᶜ=0 := by
    apply ae_iff.mp
    have hKAE : ∀ᵐ x ∂μ,x∈K := ae_iff.mpr hcarrier
    filter_upwards [hKAE,hAE] with x hx hxe
    exact ⟨hx,hxe⟩
  obtain ⟨F,hF,hFS,hFM,R,hR,hGrowth⟩ :=
    exists_positive_compact_uniform_growth_set_of_full μ s hsDim S hS hFull
  have hContact (y : Ambient d) (hy : y∈F) : newtonianPotential d μ y=1 := (hFS hy).2
  have hBall (y : Ambient d) (hy : y∈F) : ∃ C r₀ : ℝ,0≤C ∧ 0<r₀ ∧
      ∀ r : ℝ,0<r → r<r₀ → μ (Metric.ball y r)≤ENNReal.ofReal (C*r^(s : ℝ)) := by
    refine ⟨1,R,zero_le_one,hR,?_⟩
    intro r hr hrR
    simpa only [one_mul,ENNReal.ofReal_rpow_of_pos hr] using hGrowth y hy r hr hrR
  have hBound := canonical_capacitary_growth_exponent_le d hd K hK hcap F hF
    (fun x hx => (hFS hx).1) (pos_iff_ne_zero.mpr hFM) hsLower hsUpper hContact hBall
  exact not_lt_of_ge hBound hsThreshold

theorem normalized_canonical_capacitary_upperHausdorffDim_le (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    upperHausdorffDim ((μ univ)⁻¹ • μ)≤ENNReal.ofReal ((d : ℝ)-2/3) := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,hmassCap,_hmassVar,_hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,_hg,_hgi,_hloc,_hw,_hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  have hNonzero : μ≠0 := by
    intro hz
    have hm : μ univ=0 := by rw [hz];simp
    rw [hmassCap] at hm
    exact hcap.ne' hm
  rw [upperHausdorffDim_normalize μ hNonzero]
  exact canonical_capacitary_upperHausdorffDim_le d hd K hK hcap

end HarmonicMeasure.Heat

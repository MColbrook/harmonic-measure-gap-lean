module

public import CanonicalCodedWUpper
public import CanonicalExactEnergyLower
public import CapacitaryDimensionBound

@[expose] public section


/-! Manuscript heatdim on the literal canonical capacitary charge.
The normalized W limit and Hnn lower limit are conclusions. The genuine
adjacent cylinder-mass lower bound remains an explicit geometric hypothesis,
and exact dimensionality is the paper's exact-dimensional hypothesis. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem canonical_coded_heat_dimension {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (hHalf : S.attractor⊆Metric.closedBall (0 : Ambient d) (1/2))
    (p : ℝ) (hp : 0<p) (hp1 : p≤1)
    (hLower : ∀ i w,p*(S.codedMeasure ν).real (S.attractorCylinder w)≤
      (S.codedMeasure ν).real (S.attractorCylinder (i::w)))
    {s : ℝ≥0} (hExact : IsExactDimensional (S.codedMeasure ν) s)
    (hs : (d : ℝ)-1<(s : ℝ))
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    (Tendsto (fun ρ : ℝ =>
      (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/((μ univ).toReal*logScale ρ))
        (𝓝[>] (0 : ℝ)) (𝓝 ((s : ℝ)-(d : ℝ)+2))) ∧
    (∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s : ℝ)-(d : ℝ)+1-ε≤
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/
          ((μ univ).toReal*logScale ρ)) := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,hmassCap,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hM : 0<(μ univ).toReal := ENNReal.toReal_pos (by rw [hmassCap];exact hcap) (measure_ne_top μ univ)
  have hExactCanon := canonical_coded_isExactDimensional d S hd ν hcap hE hExact
  have hdR : (3 : ℝ)≤d := by exact_mod_cast hd
  have hDim := canonical_capacitary_upperHausdorffDim_le d hd S.attractor S.attractor_compact (by rw [←hmassCap];exact pos_iff_ne_zero.mpr (by rw [hmassCap];exact hcap))
  rw [hExactCanon.upperHausdorffDim_eq] at hDim
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDim
  have hsd : (s : ℝ)<(d : ℝ) := by
    simp only [ENNReal.coe_toReal,ENNReal.toReal_ofReal (show 0≤(d : ℝ)-2/3 by linarith)] at hReal
    linarith only [hReal]
  have hLow := canonical_exact_energy_lower d hd S.attractor S.attractor_compact hcap hs hsd hExactCanon ψ hψ hcψ hψn hψle hψone
  have hLowNorm : ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (((s : ℝ)-(d : ℝ)+2)-ε≤
        (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/((μ univ).toReal*logScale ρ)) ∧
      (((s : ℝ)-(d : ℝ)+1)-ε≤
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/((μ univ).toReal*logScale ρ)) := by
    intro ε hε
    have hLp : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<logScale ρ := logScale_tendsto.eventually (eventually_gt_atTop 0)
    filter_upwards [hLow (ε*(μ univ).toReal) (mul_pos hε hM),hLp] with ρ hLowρ hL
    have hw := div_le_div_of_nonneg_right hLowρ.1 hM.le
    have hh := div_le_div_of_nonneg_right hLowρ.2 hM.le
    dsimp only [μ] at hM hw hh ⊢
    constructor
    · convert! hw using 1 <;> field_simp [hM.ne',hL.ne'] <;> ring
    · convert! hh using 1 <;> field_simp [hM.ne',hL.ne'] <;> ring
  have hUpper := canonical_coded_normalized_W_upper d S hd ν hcap hE hHalf p hp hp1 hLower hExact ψ hψ hcψ hψn hψle hψone
  constructor
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hLowNorm (ε/2) (by linarith),hUpper (ε/2) (by linarith)] with ρ hLo hUp
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hLo.1,hε],by linarith only [hUp,hε]⟩
  · intro ε hε
    exact (hLowNorm ε hε).mono fun _ h => h.2

end HarmonicMeasure.Heat

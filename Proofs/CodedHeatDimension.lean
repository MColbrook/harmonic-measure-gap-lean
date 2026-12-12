module

public import CanonicalCodedHeatDimension
public import CodedHeatNormalization

@[expose] public section


/-! Manuscript Lemma4.1 (heatdim) for the actual probability-normalized
v_rho=P_(rho^2)(I-Phi_mu), literally normalizedHeatVacancy at the empty word.
The canonical-charge heat estimates and positive scaling of the actual
Hessian/gradient identify both normalized integrals exactly. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem coded_heat_dimension {I : Type*} [Fintype I] [Nonempty I]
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
    (Tendsto (fun ρ : ℝ =>
      (∫ x,ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)/logScale ρ)
        (𝓝[>] (0 : ℝ)) (𝓝 ((s : ℝ)-(d : ℝ)+2))) ∧
    (∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (s : ℝ)-(d : ℝ)+1-ε≤
        (∫ x,ψ x*normalSecond (rawHessian (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)
          (gradient (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x))/logScale ρ) := by
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hCfin : newtonianCapacityOn d S.attractor≠⊤ := by
    rw [←hmassCap]
    exact measure_ne_top μ univ
  have hC : 0<(newtonianCapacityOn d S.attractor).toReal := ENNReal.toReal_pos hcap hCfin
  have hCanonical := canonical_coded_heat_dimension d S hd ν hcap hE hHalf p hp hp1 hLower hExact hs ψ hψ hcψ hψn hψle hψone
  have hEq (ρ : ℝ) (hρ : 0<ρ) :
      ((∫ x,ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)/logScale ρ=
        (∫ x,ψ x*energyWeight (vacancy d μ (ρ^2)) x)/((μ univ).toReal*logScale ρ)) ∧
      ((∫ x,ψ x*normalSecond (rawHessian (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)
          (gradient (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x))/logScale ρ=
        (∫ x,ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x))/
          ((μ univ).toReal*logScale ρ)) := by
    have hv : ContDiff ℝ 2 (vacancy d μ (ρ^2)) :=
      (vacancy_contDiff d hd μ S.attractor S.attractor_compact hcarrier (sq_pos_of_pos hρ)).of_le (by simp)
    have hFun : Annular.normalizedHeatVacancy d S ν [] (ρ^2)=
        fun x => (newtonianCapacityOn d S.attractor).toReal⁻¹*vacancy d μ (ρ^2) x :=
      funext fun x => (coded_root_heat_eq_canonical_normalization d S hd ν hcap hE (sq_pos_of_pos hρ) x).2
    have hW : (fun x => ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)=
        fun x => (newtonianCapacityOn d S.attractor).toReal⁻¹*(ψ x*energyWeight (vacancy d μ (ρ^2)) x) := by
      funext x
      rw [hFun,(positive_scaled_heat_jets d _ hv (inv_pos.mpr hC) x).1]
      ring
    have hH : (fun x => ψ x*normalSecond (rawHessian (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)
          (gradient (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x))=
        fun x => (newtonianCapacityOn d S.attractor).toReal⁻¹*
          (ψ x*normalSecond (rawHessian (vacancy d μ (ρ^2)) x) (gradient (vacancy d μ (ρ^2)) x)) := by
      funext x
      rw [hFun,(positive_scaled_heat_jets d _ hv (inv_pos.mpr hC) x).2]
      ring
    constructor
    · rw [hW,integral_const_mul,hmassCap]
      ring
    · rw [hH,integral_const_mul,hmassCap]
      ring
  have hPos : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ := self_mem_nhdsWithin
  constructor
  · apply hCanonical.1.congr'
    filter_upwards [hPos] with ρ hρ
    exact (hEq ρ hρ).1.symm
  · intro ε hε
    filter_upwards [hCanonical.2 ε hε,hPos] with ρ hLowerρ hρ
    rwa [(hEq ρ hρ).2]

end HarmonicMeasure.Heat

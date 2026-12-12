module

public import AnnularHeatIntegrability
public import AnnularParentRecurrence
public import GaussianHeatReflection
public import AnnularRescaling
public import NewtonianCanonical

@[expose] public section


/-!
The probability-normalised heat vacancy equals the capacitary heat vacancy divided by the capacity. The derivative identities follow from `AnnularRescaling`.
-/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

variable {I : Type*} [Fintype I] [Nonempty I]
  [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]

theorem coded_root_vacancy_eq_canonical_normalization
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    (x : Ambient d) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    Annular.normalizedCylinderVacancy d S ν [] x=
      (newtonianCapacityOn d S.attractor).toReal⁻¹*(1-(newtonianPotential d μ x).toReal) := by
  dsimp only
  let C := newtonianCapacityOn d S.attractor
  have hCfin : C≠⊤ := newtonianCapacityOn_ne_top d S.attractor S.attractor_compact
    (nonempty_of_newtonianCapacityOn_ne_zero d S.attractor hcap)
  have hC : 0<C.toReal := ENNReal.toReal_pos hcap hCfin
  let piProb : ProbabilityMeasure (Ambient d) := ⟨S.codedMeasure ν,inferInstance⟩
  have hCanon := canonicalCapacitaryMeasure_eq_smul_minimizing_probability d hd S.attractor
    S.attractor_compact hcap piProb (S.codedMeasure_carried_by_attractor ν) hE
  have hPot : (newtonianPotential d (canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact) x).toReal=
      C.toReal*(newtonianPotential d (S.codedMeasure ν) x).toReal := by
    rw [hCanon,newtonianPotential_smul,ENNReal.toReal_mul]
    rfl
  rw [Annular.actual_Uw_root,ENNReal.toReal_inv,hPot]
  change C.toReal⁻¹-(newtonianPotential d (S.codedMeasure ν) x).toReal=
    C.toReal⁻¹*(1-C.toReal*(newtonianPotential d (S.codedMeasure ν) x).toReal)
  field_simp [hC.ne'] <;> ring

theorem coded_root_heat_eq_canonical_normalization
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    {t : ℝ} (ht : 0<t) (x : Ambient d) :
    let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
    Integrable (fun y => kernel d t (x-y)*Annular.normalizedCylinderVacancy d S ν [] y) ∧
      Annular.normalizedHeatVacancy d S ν [] t x=
        (newtonianCapacityOn d S.attractor).toReal⁻¹*vacancy d μ t x := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,_hcarrier,_hmassEnergy,_hmassCap,_hmassVar,hU,_hdata⟩ :=
    canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hVac := vacancy_eq_heat_convolution d hd μ hU ht x
  have hEq : (fun y => kernel d t (x-y)*Annular.normalizedCylinderVacancy d S ν [] y)=
      (fun y => (newtonianCapacityOn d S.attractor).toReal⁻¹*
        (kernel d t (x-y)*(1-(newtonianPotential d μ y).toReal))) := by
    funext y
    rw [coded_root_vacancy_eq_canonical_normalization d S hd ν hcap hE y]
    ring
  refine ⟨by rw [hEq];exact hVac.1.const_mul _,?_⟩
  rw [Annular.normalizedHeatVacancy,Annular.heatConvolution_eq_reflected,hEq,integral_const_mul,←hVac.2]

theorem unitGradient_positive_smul (d : ℕ) (a : Ambient d) {c : ℝ} (hc : 0<c) :
    unitGradient (c • a)=unitGradient a := by
  unfold unitGradient
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul]
  congr 1
  field_simp [hc.ne'] <;> ring

theorem normalSecond_positive_smul (d : ℕ) (H : Ambient d →L[ℝ] Ambient d)
    (a : Ambient d) {c : ℝ} (hc : 0<c) :
    normalSecond (c • H) (c • a)=c*normalSecond H a := by
  simp only [normalSecond,unitGradient_positive_smul d a hc,
    ContinuousLinearMap.smul_apply,real_inner_smul_right]

 theorem positive_scaled_heat_jets (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ 2 v) {c : ℝ} (hc : 0<c) (x : Ambient d) :
    energyWeight (fun y => c*v y) x=c*energyWeight v x ∧
    normalSecond (rawHessian (fun y => c*v y) x) (gradient (fun y => c*v y) x)=
      c*normalSecond (rawHessian v x) (gradient v x) := by
  have hAnn : annularRescale d v 0 1 c=(fun y => c*v y) := by
    funext y
    simp only [annularRescale,inv_one,sub_zero,one_smul]
  have hW := annularRescale_energyWeight d v hv 0 x 1 c (by norm_num) hc
  have hG := annularRescale_gradient d v hv 0 x 1 c
  have hH := annularRescale_rawHessian d v hv 0 x 1 c
  simp only [hAnn,one_pow,div_one,inv_one,sub_zero,one_smul] at hW hG hH
  refine ⟨hW,?_⟩
  rw [hG,hH]
  exact normalSecond_positive_smul d _ _ hc

end HarmonicMeasure.Heat

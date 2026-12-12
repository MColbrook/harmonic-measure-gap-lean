module

public import CodedHeatNormalization
public import HeatVacancyPDE
public import HarmonicMeasure.Reduction.CurvatureMean

@[expose] public section


/-! Actual C-infinity, strict positivity and probability-source data for the
literal root heat vacancy. The Laplacian is the actual Gaussian smoothing
of the equilibrium probability, with integral exactly one. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem hessianTrace_const_mul (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ 2 v) (c : ℝ) (x : Ambient d) :
    hessianTrace (fun y => c*v y) x=c*hessianTrace v x := by
  have hAnn : annularRescale d v 0 1 c=(fun y => c*v y) := by
    funext y
    simp only [annularRescale,inv_one,sub_zero,one_smul]
  have hH := annularRescale_rawHessian d v hv 0 x 1 c
  simp only [hAnn,one_pow,div_one,inv_one,sub_zero,one_smul] at hH
  unfold hessianTrace
  rw [hH]
  change LinearMap.trace ℝ (Ambient d) (c • (rawHessian v x).toLinearMap)=_
  rw [map_smul]
  rfl

theorem coded_root_heat_source_data {I : Type*} [Fintype I] [Nonempty I]
    [TopologicalSpace I] [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
    (d : ℕ) [NeZero d] (S : SimilaritySystem I (Ambient d)) (hd : 3≤d)
    (ν : Measure (ℕ → I)) [IsProbabilityMeasure ν]
    (hcap : newtonianCapacityOn d S.attractor≠0)
    (hE : newtonianEnergy d (S.codedMeasure ν)=(newtonianCapacityOn d S.attractor)⁻¹)
    {t : ℝ} (ht : 0<t) :
    let v := Annular.normalizedHeatVacancy d S ν [] t
    ContDiff ℝ ∞ v ∧ (∀ x,0<v x) ∧ (∀ x,0<hessianTrace v x) ∧
      Integrable (hessianTrace v) volume ∧ (∫ x,hessianTrace v x)=1 := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd S.attractor S.attractor_compact
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,hg,_hgi,_hloc,hw,hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd S.attractor S.attractor_compact
  letI : IsFiniteMeasure μ := hfinite
  have hmass : 0<μ univ := by rw [hmassCap];exact pos_iff_ne_zero.mpr hcap
  have hCfin : newtonianCapacityOn d S.attractor≠⊤ := by
    rw [←hmassCap]
    exact measure_ne_top μ univ
  have hC : 0<(newtonianCapacityOn d S.attractor).toReal := ENNReal.toReal_pos hcap hCfin
  have hFun : Annular.normalizedHeatVacancy d S ν [] t=
      fun x => (newtonianCapacityOn d S.attractor).toReal⁻¹*vacancy d μ t x :=
    funext fun x => (coded_root_heat_eq_canonical_normalization d S hd ν hcap hE ht x).2
  have hv := vacancy_contDiff d hd μ S.attractor S.attractor_compact hcarrier ht
  have hTrace : hessianTrace (Annular.normalizedHeatVacancy d S ν [] t)=
      fun x => (newtonianCapacityOn d S.attractor).toReal⁻¹*density d μ t x := by
    funext x
    rw [hFun,hessianTrace_const_mul d _ (hv.of_le (by simp)),
      hessianTrace_vacancy_eq_density d hd μ S.attractor S.attractor_compact hcarrier hU hg hw hsource ht]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [hFun]
    exact contDiff_const.mul hv
  · intro x
    rw [hFun]
    exact mul_pos (inv_pos.mpr hC)
      (vacancy_pos_le_one d hd μ S.attractor S.attractor_compact hcarrier hmass hU ht x).1
  · intro x
    rw [hTrace]
    exact mul_pos (inv_pos.mpr hC) (density_pos d μ S.attractor S.attractor_compact hcarrier hmass ht x)
  · rw [hTrace]
    exact (density_integrable d μ ht).const_mul _
  · rw [hTrace,integral_const_mul,density_integral_mass d μ ht,hmassCap]
    exact inv_mul_cancel₀ hC.ne'

end HarmonicMeasure.Heat

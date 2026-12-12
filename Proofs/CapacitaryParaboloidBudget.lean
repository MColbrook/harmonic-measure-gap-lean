module

public import ParaboloidWeightedBudget
public import NewtonianCanonical
public import HeatVacancyPDE
public import HeatVacancyEnergy
public import HeatKernelIntegration
public import HeatPositivity

@[expose] public section


/-! Concrete capacitary heat data and the manuscript weighted area estimate.
The measure is the canonical actual capacitary charge. All weak-gradient,
source, mass and energy facts are obtained from its proved source theorem;
they are not additional premises of the paper-domain statements. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_vacancy_analytic_data (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∀ t : ℝ,0<t →
      ContDiff ℝ ∞ (vacancy d μ t) ∧
      (∀ x,0<vacancy d μ t x ∧ vacancy d μ t x≤1) ∧
      hessianTrace (vacancy d μ t)=density d μ t ∧
      Integrable (hessianTrace (vacancy d μ t)) ∧
      (∫ x,hessianTrace (vacancy d μ t) x)=(μ univ).toReal ∧
      Integrable (fun x => ‖gradient (vacancy d μ t) x‖^2) ∧
      (∫ x,‖gradient (vacancy d μ t) x‖^2)≤(μ univ).toReal := by
  dsimp only
  obtain ⟨g,hfinite,_hregular,hcarrier,hmassEnergy,hmassCap,_hmassVar,hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,hg,_hgi,_hloc,hw,hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  let μ := canonicalCapacitaryMeasure d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  have hmass : 0<μ univ := by rw [hmassCap];exact hcap
  have hGmass : (∫ x,‖g x‖^2)=(μ univ).toReal := by
    rw [hmassEnergy,ENNReal.toReal_ofReal (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg (g x)) (2 : ℝ)))]
    simp only [Real.rpow_two]
  intro t ht
  have hTrace : hessianTrace (vacancy d μ t)=density d μ t := funext
    (hessianTrace_vacancy_eq_density d hd μ K hK hcarrier hU hg hw hsource ht)
  have hG : MemLp (gradient (vacancy d μ t)) 2 volume :=
    memLp_gradient_vacancy d hd μ K hK hcarrier hU hg hw ht
  refine ⟨vacancy_contDiff d hd μ K hK hcarrier ht,
    vacancy_pos_le_one d hd μ K hK hcarrier hmass hU ht,hTrace,?_,?_,?_,?_⟩
  · rw [hTrace]
    exact density_integrable d μ ht
  · rw [hTrace]
    exact density_integral_mass d μ ht
  · exact (memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mp hG
  · exact (integral_sq_gradient_vacancy_le d hd μ K hK hcarrier hU hg hw ht).trans_eq hGmass

theorem canonical_capacitary_paraboloid_area_budget (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ B C : ℝ,0≤B ∧ 0≤C ∧ ∀ t : ℝ,0<t → ∀ α : ℝ,0<α →
      (∫ x,paraboloidDefect d (vacancy d μ t) α x*ψ x)≤α⁻¹*(∫ x,ψ x*density d μ t x)+
        B*(μ univ).toReal/(α*Real.sqrt α)+C*(μ univ).toReal/α^2 := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨B,C,hB0,hC0,hUniversal⟩ := exists_test_paraboloid_area_constants d (by omega) ψ hψ hcψ hψn
  refine ⟨B,C,hB0,hC0,?_⟩
  intro t ht α hα
  obtain ⟨hv,hpos,hTrace,hfi,hmass,hgi,henergy⟩ := canonical_capacitary_vacancy_analytic_data d hd K hK hcap t ht
  have hf (x : Ambient d) : 0≤hessianTrace (vacancy d μ t) x := by
    rw [hTrace]
    change 0≤∫ y,kernel d t (x-y) ∂μ
    exact integral_nonneg (fun y => (kernel_pos d ht (x-y)).le)

  have hBudget := hUniversal (vacancy d μ t) hv (fun x => (hpos x).1) hf hfi 1 zero_le_one
    (fun x => (hpos x).2) hgi α hα
  rw [hmass,hTrace] at hBudget
  have hBpart := mul_le_mul_of_nonneg_left (add_le_add_left henergy (μ univ).toReal)
    (by positivity : 0≤B/(2*α*Real.sqrt α))
  have hCpart := mul_le_mul_of_nonneg_left henergy (by positivity : 0≤C/α^2)
  have heq : B/(2*α*Real.sqrt α)*((μ univ).toReal+(μ univ).toReal)=B*(μ univ).toReal/(α*Real.sqrt α) := by ring
  rw [heq] at hBpart
  simp only [μ,div_eq_mul_inv] at hBudget hBpart hCpart ⊢
  nlinarith only [hBudget,hBpart,hCpart]

end HarmonicMeasure.Heat

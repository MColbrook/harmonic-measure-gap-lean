module

public import CapacitaryParaboloidBudget
public import ParaboloidOpeningFubini
public import OpeningErrorIntegrals

@[expose] public section


/-! Uniform integrated opening-area budget for the actual capacitary heat
flow. Fixed test constants are chosen before every heat time and finite
opening endpoint. The exact error integrals are kernel-checked. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_integrated_paraboloid_area (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ B C : ℝ,0≤B ∧ 0≤C ∧ ∀ t : ℝ,0<t → ∀ T : ℝ,1≤T →
      (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d (vacancy d μ t) α x)≤
        Real.log T*(∫ x,ψ x*density d μ t x)+(2*B+C)*(μ univ).toReal := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨B,C,hB0,hC0,hArea⟩ := canonical_capacitary_paraboloid_area_budget d hd K hK hcap ψ hψ hcψ hψn
  refine ⟨B,C,hB0,hC0,?_⟩
  intro t ht T hT
  let v := vacancy d μ t
  let M := (μ univ).toReal
  let N := ∫ x,ψ x*density d μ t x
  obtain ⟨hv,hpos,hTrace,hfi,hmass,hgi,henergy⟩ := canonical_capacitary_vacancy_analytic_data d hd K hK hcap t ht
  have hf (x : Ambient d) : 0≤hessianTrace v x := by
    rw [hTrace]
    change 0≤∫ y,kernel d t (x-y) ∂μ
    exact integral_nonneg (fun y => (kernel_pos d ht (x-y)).le)
  obtain ⟨hi1,hi2,hi3,he1,he2,he3⟩ := opening_error_integrability_and_bounds hT
  have hI : IntegrableOn (fun α : ℝ => ∫ x,ψ x*paraboloidDefect d v α x) (Icc 1 T) :=
    paraboloid_opening_integral_integrable d (by omega) v hv (fun x => (hpos x).1) hf ψ hψ hcψ zero_lt_one T
  have hRhs := ((hi1.const_mul N).add (hi2.const_mul (B*M))).add (hi3.const_mul (C*M))
  have hPoint (α : ℝ) (hα : 0<α) : (∫ x,ψ x*paraboloidDefect d v α x)≤
      N*α⁻¹+(B*M)*(1/(α*Real.sqrt α))+(C*M)*(1/α^2) := by
    have h := hArea t ht α hα
    change (∫ x,paraboloidDefect d v α x*ψ x)≤α⁻¹*N+B*M/(α*Real.sqrt α)+C*M/α^2 at h
    have he : (∫ x,paraboloidDefect d v α x*ψ x)=∫ x,ψ x*paraboloidDefect d v α x :=
      integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
    rw [he] at h
    convert! h using 1 <;> ring
  have hCompare : (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)≤
      ∫ α in Icc (1 : ℝ) T,N*α⁻¹+(B*M)*(1/(α*Real.sqrt α))+(C*M)*(1/α^2) := by
    apply integral_mono_ae hI hRhs
    filter_upwards [ae_restrict_mem measurableSet_Icc] with α hα
    exact hPoint α (lt_of_lt_of_le zero_lt_one hα.1)
  have ha2 := integral_add ((hi1.const_mul N).add (hi2.const_mul (B*M))) (hi3.const_mul (C*M))
  have ha1 := integral_add (hi1.const_mul N) (hi2.const_mul (B*M))
  simp only [Pi.add_apply] at hCompare ha2 ha1
  rw [ha2,ha1,integral_const_mul,integral_const_mul,integral_const_mul,he1] at hCompare
  have hB := mul_le_mul_of_nonneg_left he2 (show 0≤B*M from mul_nonneg hB0 ENNReal.toReal_nonneg)
  have hC := mul_le_mul_of_nonneg_left he3 (show 0≤C*M from mul_nonneg hC0 ENNReal.toReal_nonneg)
  change (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)≤Real.log T*N+(2*B+C)*M
  nlinarith only [hCompare,hB,hC]

end HarmonicMeasure.Heat

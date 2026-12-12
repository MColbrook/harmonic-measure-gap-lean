module

public import OpeningImproperBudget
public import CapacitaryOpeningArea

@[expose] public section


/-! Literal manuscript Eq(opening), including absolute convergence and a single
explicit error chosen before every heat time. The measure and Hessian are the
actual canonical capacitary source and actual normalized heat vacancy. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat
set_option maxHeartbeats 1000000

 theorem canonical_capacitary_improper_opening (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ B C : ℝ,0≤B ∧ 0≤C ∧ ∀ t : ℝ,0<t →
      let v := vacancy d μ t
      let L := paraboloidOpening d v
      let R := fun x α => 1-(1-α⁻¹ • rawHessian v x).det-density d μ t x/α
      (∀ x,IntegrableOn (R x) (Ioi (L x))) ∧
      Integrable (fun x => ψ x*(L x-1+∫ α in Ioi (L x),R x α)) ∧
      (∫ x,ψ x*(L x-1+∫ α in Ioi (L x),R x α))≤
        (∫ x,ψ x*density d μ t x*Real.log (L x))+(2*B+C)*(μ univ).toReal := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨B,C,hB,hC,hArea⟩ := canonical_capacitary_integrated_paraboloid_area d hd K hK hcap ψ hψ hcψ hψn
  refine ⟨B,C,hB,hC,?_⟩
  intro t ht
  obtain ⟨hv,hpos,hTrace,hfi,hmass,hgi,henergy⟩ :=
    canonical_capacitary_vacancy_analytic_data d hd K hK hcap t ht
  have hf (x : Ambient d) : 0≤hessianTrace (vacancy d μ t) x := by
    rw [hTrace]
    change 0≤∫ y,kernel d t (x-y) ∂μ
    exact integral_nonneg (fun y => (kernel_pos d ht (x-y)).le)
  have hOpeningArea : ∀ T : ℝ,1≤T →
      (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d (vacancy d μ t) α x)≤
        Real.log T*(∫ x,ψ x*hessianTrace (vacancy d μ t) x)+(2*B+C)*(μ univ).toReal := by
    intro T hT
    rw [hTrace]
    exact hArea t ht T hT
  have hBudget := paraboloid_improper_opening_budget d (by omega) (vacancy d μ t) ψ
    hv (fun x => (hpos x).1) hf hψ hcψ ((2*B+C)*(μ univ).toReal) hOpeningArea
  refine ⟨?_,?_⟩
  · intro x
    have hi := integrableOn_hessian_determinant_remainder d (vacancy d μ t) hv x
      (paraboloidOpening_bounds d (vacancy d μ t) x).1
    rwa [hTrace] at hi
  · dsimp only at hBudget
    rw [hTrace] at hBudget
    exact hBudget

end HarmonicMeasure.Heat

module

public import ParaboloidOpeningLowerIntegral
public import CapacitaryOpeningArea

@[expose] public section


/-! Entropy comparison for the literal canonical capacitary heat vacancy.
The constant is chosen before all positive heat times. The finite opening
endpoint is genuinely obtained from the compact test support at each time. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_opening_entropy_comparison (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ D : ℝ,0≤D ∧ ∀ t : ℝ,0<t →
      (∫ x,ψ x*paraboloidOpening d (vacancy d μ t) x)≤
        (∫ x,ψ x*density d μ t x*Real.log (paraboloidOpening d (vacancy d μ t) x))+D := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  let M := (μ univ).toReal
  obtain ⟨B,C,hB0,hC0,hArea⟩ := canonical_capacitary_integrated_paraboloid_area d hd K hK hcap ψ hψ hcψ hψn
  obtain ⟨S0,hS0⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  let S := max S0 0
  have hS : 0≤S := le_max_right _ _
  have hψS (x : Ambient d) : ψ x≤S := ((le_abs_self _).trans (hS0 x)).trans (le_max_left _ _)
  let D := (∫ x,ψ x)+((d : ℝ)/2)*S*M+(2*B+C)*M
  have hD : 0≤D := by
    dsimp only [D]
    exact add_nonneg (add_nonneg (integral_nonneg hψn) (by positivity)) (by positivity)
  refine ⟨D,hD,?_⟩
  intro t ht
  let v := vacancy d μ t
  obtain ⟨hv,hpos,hTrace,hfi,hmass,hgi,henergy⟩ := canonical_capacitary_vacancy_analytic_data d hd K hK hcap t ht
  have hf (x : Ambient d) : 0≤hessianTrace v x := by
    rw [hTrace]
    change 0≤∫ y,kernel d t (x-y) ∂μ
    exact integral_nonneg (fun y => (kernel_pos d ht (x-y)).le)
  have hψfi : Integrable (fun x => ψ x*hessianTrace v x) :=
    (hψ.continuous.mul (smooth_hessianTrace_continuous d v hv)).integrable_of_hasCompactSupport hcψ.mul_right
  have hMassBound : (∫ x,ψ x*hessianTrace v x)≤S*M := by
    calc
      _≤∫ x,S*hessianTrace v x := integral_mono hψfi (hfi.const_mul S)
        (fun x => mul_le_mul_of_nonneg_right (hψS x) (hf x))
      _=S*M := by rw [integral_const_mul,hmass]
  obtain ⟨T,hT,hTL⟩ := exists_opening_bound_on_test_support d (by omega) v ψ hv (fun x => (hpos x).1) hcψ
  have hLower := paraboloid_opening_lower_integral d (by omega) v ψ hv (fun x => (hpos x).1) hf hψ hcψ hψn hT hTL
  have hUpper := hArea t ht T hT
  rw [hTrace] at hLower hMassBound
  have hScaled := mul_le_mul_of_nonneg_left hMassBound (show 0≤(d : ℝ)/2 by positivity)
  change (∫ x,ψ x*paraboloidOpening d v x)≤
    (∫ x,ψ x*density d μ t x*Real.log (paraboloidOpening d v x))+D
  change (∫ x,ψ x*paraboloidOpening d v x)≤(∫ x,ψ x)+
    (∫ x,ψ x*density d μ t x*Real.log (paraboloidOpening d v x))+
    ((d : ℝ)/2)*(∫ x,ψ x*density d μ t x)+
    (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)-
    Real.log T*(∫ x,ψ x*density d μ t x) at hLower
  change (∫ α in Icc (1 : ℝ) T,∫ x,ψ x*paraboloidDefect d v α x)≤
    Real.log T*(∫ x,ψ x*density d μ t x)+(2*B+C)*M at hUpper
  dsimp only [D]
  nlinarith only [hLower,hUpper,hScaled]

end HarmonicMeasure.Heat

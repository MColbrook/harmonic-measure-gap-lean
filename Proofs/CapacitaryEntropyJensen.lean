module

public import CapacitaryOpeningEntropy
public import EntropyVariational

@[expose] public section


/-! Jensen correction for the actual canonical heat vacancy. The literal
source density is strictly positive and all four required compact weighted
integrabilities are proved. No positive weighted test mass is assumed. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_entropy_correction (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ D c : ℝ,0≤D ∧ 0≤c ∧ ∀ t : ℝ,0<t →
      let Y := ∫ x,ψ x*paraboloidOpening d (vacancy d μ t) x
      let H := ∫ x,ψ x*density d μ t x*Real.log (density d μ t x)
      Y≤H+D+c*Real.log (max 1 Y) ∧
      (1/2 : ℝ)*(∫ x,ψ x*energyWeight (vacancy d μ t) x)≤H+D+c*Real.log (max 1 Y) := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,_hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,_hg,_hgi,_hloc,_hw,_hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  have hmassPos : 0<μ univ := by rw [hmassCap];exact hcap
  let M := (μ univ).toReal
  obtain ⟨D0,hD0,hOpening⟩ := canonical_capacitary_opening_entropy_comparison d hd K hK hcap ψ hψ hcψ hψn
  obtain ⟨S0,hS0⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  let S := max S0 0
  have hS : 0≤S := le_max_right _ _
  have hψS (x : Ambient d) : ψ x≤S := ((le_abs_self _).trans (hS0 x)).trans (le_max_left _ _)
  refine ⟨D0+1,S*M,by positivity,by positivity,?_⟩
  intro t ht
  let v := vacancy d μ t
  let f := density d μ t
  let L := paraboloidOpening d v
  let Y := ∫ x,ψ x*L x
  let H := ∫ x,ψ x*f x*Real.log (f x)
  let N := ∫ x,ψ x*f x
  let A := max 1 Y
  obtain ⟨hv,hpos,hTrace,hfi,hmass,hgi,henergy⟩ := canonical_capacitary_vacancy_analytic_data d hd K hK hcap t ht
  have hfPos (x : Ambient d) : 0<f x := density_pos d μ K hK hcarrier hmassPos ht x
  have hfCont : Continuous f := (density_contDiff d μ K hK hcarrier t).continuous
  have hLPos (x : Ambient d) : 0<L x := lt_of_lt_of_le zero_lt_one (paraboloidOpening_bounds d v x).1
  have hψfi : Integrable (fun x => ψ x*f x) :=
    (hψ.continuous.mul hfCont).integrable_of_hasCompactSupport hcψ.mul_right
  have hψff : Integrable (fun x => ψ x*f x*Real.log (f x)) :=
    ((hψ.continuous.mul hfCont).mul (hfCont.log (fun x => (hfPos x).ne'))).integrable_of_hasCompactSupport hcψ.mul_right.mul_right
  obtain ⟨hψL,hψfL⟩ := compact_paraboloid_opening_integrabilities d (by omega) v ψ hv (fun x => (hpos x).1) hψ hcψ
  rw [hTrace] at hψfL
  have hA : 0<A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hLogA : 0≤Real.log A := Real.log_nonneg (le_max_left _ _)
  have hJensen := integral_entropy_variational volume ψ f L hψn hfPos hLPos hψfi hψL hψff hψfL hA
  have hY : 0≤Y := integral_nonneg (fun x => mul_nonneg (hψn x) (hLPos x).le)
  have hN0 : 0≤N := integral_nonneg (fun x => mul_nonneg (hψn x) (hfPos x).le)
  have hN : N≤S*M := by
    calc
      _≤∫ x,S*f x := integral_mono hψfi ((density_integrable d μ ht).const_mul S)
        (fun x => mul_le_mul_of_nonneg_right (hψS x) (hfPos x).le)
      _=S*M := by rw [integral_const_mul,density_integral_mass d μ ht]
  have hAY : A⁻¹*Y≤1 := by
    rw [←div_eq_inv_mul]
    exact (div_le_one hA).mpr (le_max_right _ _)
  have hLogN := mul_le_mul_of_nonneg_left hN hLogA
  have hOpen := hOpening t ht
  have hW : (1/2 : ℝ)*(∫ x,ψ x*energyWeight v x)≤Y := by
    have hiW : Integrable (fun x => ψ x*energyWeight v x) :=
      (hψ.continuous.mul (smooth_energyWeight_continuous d v hv (fun x => (hpos x).1))).integrable_of_hasCompactSupport hcψ.mul_right
    calc
      _=∫ x,(1/2 : ℝ)*(ψ x*energyWeight v x) := (integral_const_mul _ _).symm
      _≤Y := integral_mono (hiW.const_mul (1/2 : ℝ)) hψL (fun x => by
        have hh := mul_le_mul_of_nonneg_left (paraboloidOpening_bounds d v x).2.2 (hψn x)
        nlinarith only [hh])
  change (∫ x,ψ x*f x*Real.log (L x))≤H+Real.log A*N+A⁻¹*Y-N at hJensen
  change Y≤(∫ x,ψ x*f x*Real.log (L x))+D0 at hOpen
  change Y≤H+(D0+1)+(S*M)*Real.log A ∧
    (1/2 : ℝ)*(∫ x,ψ x*energyWeight v x)≤H+(D0+1)+(S*M)*Real.log A
  constructor <;> nlinarith only [hJensen,hOpen,hAY,hN0,hLogN,hW]

end HarmonicMeasure.Heat

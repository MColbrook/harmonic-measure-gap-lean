module

public import CapacitaryParaboloidBudget
public import MarkLogarithms

@[expose] public section


/-! A genuine uniform entropy growth bound for the actual canonical density,
from its global Gaussian upper bound and exact finite source mass. -/
noncomputable section
open Filter MeasureTheory Set InnerProductSpace
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.Analytic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace HarmonicMeasure.Heat

theorem canonical_capacitary_density_entropy_growth (d : ℕ) (hd : 3≤d)
    (K : Set (Ambient d)) (hK : IsCompact K) (hcap : 0<newtonianCapacityOn d K)
    (ψ : Ambient d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0≤ψ x) :
    let μ := canonicalCapacitaryMeasure d hd K hK
    ∃ B : ℝ,0≤B ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))≤B*logScale ρ := by
  dsimp only
  let μ := canonicalCapacitaryMeasure d hd K hK
  obtain ⟨g,hfinite,_hregular,hcarrier,_hmassEnergy,hmassCap,_hmassVar,_hU,
    _hEnergy,_hAE,_hpolar,_hIfinite,_hUlp,_hg,_hgi,_hloc,_hw,_hsource,_happrox⟩ :=
      canonicalCapacitaryMeasure_source_data d hd K hK
  letI : IsFiniteMeasure μ := hfinite
  have hmassPos : 0<μ univ := by rw [hmassCap];exact hcap
  let M := (μ univ).toReal
  obtain ⟨S0,hS0⟩ := hcψ.exists_bound_of_continuous hψ.continuous
  let S := max S0 0
  have hS : 0≤S := le_max_right _ _
  have hψS (x : Ambient d) : ψ x≤S := ((le_abs_self _).trans (hS0 x)).trans (le_max_left _ _)
  refine ⟨((d : ℝ)+1)*S*M,by positivity,?_⟩
  have hLog := eventually_global_density_log_upper d μ K hK hcarrier hmassPos 1 zero_lt_one
  have hLp : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<logScale ρ :=
    logScale_tendsto.eventually (eventually_gt_atTop 0)
  filter_upwards [hLog,hLp,self_mem_nhdsWithin] with ρ hLogρ hL hρ
  have ht : 0<ρ^2 := sq_pos_of_pos hρ
  let f := density d μ (ρ^2)
  have hfPos (x : Ambient d) : 0<f x := density_pos d μ K hK hcarrier hmassPos ht x
  have hfCont : Continuous f := (density_contDiff d μ K hK hcarrier (ρ^2)).continuous
  have hψfi : Integrable (fun x => ψ x*f x) :=
    (hψ.continuous.mul hfCont).integrable_of_hasCompactSupport hcψ.mul_right
  have hψff : Integrable (fun x => ψ x*f x*Real.log (f x)) :=
    ((hψ.continuous.mul hfCont).mul (hfCont.log (fun x => (hfPos x).ne'))).integrable_of_hasCompactSupport hcψ.mul_right.mul_right
  have hN : (∫ x,ψ x*f x)≤S*M := by
    calc
      _≤∫ x,S*f x := integral_mono hψfi ((density_integrable d μ ht).const_mul S)
        (fun x => mul_le_mul_of_nonneg_right (hψS x) (hfPos x).le)
      _=S*M := by rw [integral_const_mul,density_integral_mass d μ ht]
  have hBound : (∫ x,ψ x*f x*Real.log (f x))≤((d : ℝ)+1)*logScale ρ*(∫ x,ψ x*f x) := by
    calc
      _≤∫ x,(((d : ℝ)+1)*logScale ρ)*(ψ x*f x) :=
        integral_mono hψff (hψfi.const_mul (((d : ℝ)+1)*logScale ρ)) (fun x => by
          have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp (hLogρ x))
            (mul_nonneg (hψn x) (hfPos x).le)
          convert! hh using 1 <;> ring)
      _=_ := integral_const_mul _ _
  have hScaled := mul_le_mul_of_nonneg_left hN (show 0≤((d : ℝ)+1)*logScale ρ by positivity)
  change (∫ x,ψ x*f x*Real.log (f x))≤(((d : ℝ)+1)*S*M)*logScale ρ
  nlinarith only [hBound,hScaled]

end HarmonicMeasure.Heat

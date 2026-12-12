module

public import PalomarAnalyticStatementBridges
public import FirstDimensionTheorem
public import MainDimensionTheorem
public import MainDimensionCorollaries
public import CapacitaryParaboloidEntropy

@[expose] public section

set_option backward.proofsInPublic true


/-!
The uniform dimension gap, the sharper finite-dimensional bounds, and the supporting-paraboloid estimates in the notation of the statement.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric
open scoped ENNReal NNReal Topology ContDiff InnerProductSpace BigOperators
namespace PalomarHarmonic.Proofs

theorem theorem_1_1 (d : ℕ) (hd : 3 ≤ d) : D d ≤ (d : ℝ)-2/3 := by
  rw [D_eq_native]
  exact HarmonicMeasure.Paper.uniform_dimension_bound d hd


theorem theorem_1_2 : D 3 < 102/49 ∧ ∀ d : ℕ,4 ≤ d →
  let m := (d-1 : ℕ); let a := Real.exp (-2); let t := positiveRoot (m : ℝ) a
  D d < (d : ℝ)-1+a ∧ 0 < t ∧ t < 1 ∧ quadraticCoefficient (m : ℝ) a*t^2+t-a=0 ∧
    D d ≤ (d : ℝ)-2+(1-t)⁻¹ := by
  constructor
  · simpa only [D_eq_native] using HarmonicMeasure.Paper.dimension_three_strict_bound
  · intro d hd4
    dsimp only
    have hd : 3 ≤ d := by omega
    have hm : 0 < (((d-1 : ℕ) : ℝ)) := by
      exact_mod_cast (show 0 < d-1 by omega)
    have ha : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
    obtain ⟨hpos, hroot⟩ := HarmonicMeasure.quadratic_root_properties hm ha
    have hlt : HarmonicMeasure.positiveRoot ((d-1 : ℕ) : ℝ) (Real.exp (-2)) < 1 :=
      (HarmonicMeasure.positive_root_lt_threshold hm ha).trans
        ((div_lt_iff₀ (by positivity : 0 < 1 + Real.exp (-2 : ℝ))).mpr (by linarith))
    refine ⟨?_, hpos, hlt, hroot, ?_⟩
    · simpa only [D_eq_native] using HarmonicMeasure.Paper.dimension_strict_exp_bound d hd
    · simpa only [D_eq_native, positiveRoot, quadraticCoefficient,
        HarmonicMeasure.positiveRoot, HarmonicMeasure.quadraticCoefficient] using
        HarmonicMeasure.Paper.dimension_finite_root_bound d hd


theorem lemma_3_1 (d : ℕ) (hd : 3 ≤ d) (K : Set (E d)) (hK : IsCompact K)
    (hcap : capacity d K ≠ 0) (ψ : E d→ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (hψn : ∀ x,0 ≤ ψ x) :
  let μ := charge d hd K hK hcap
  ∃ R : ℝ→ℝ, Tendsto (fun ρ =>  R ρ/ell ρ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ ρ : ℝ,0 < ρ → 0 ≤ R ρ ∧
      (1/2 : ℝ)*(∫ x,ψ x*W (vacancy d μ (ρ^2)) x) ≤ 
        (∫ x,ψ x*density d μ (ρ^2) x*Real.log (density d μ (ρ^2) x))+R ρ := by
  dsimp only
  obtain ⟨R, hR, hbound⟩ :=
    HarmonicMeasure.Heat.canonical_capacitary_paraboloid_entropy d hd K hK
      (pos_iff_ne_zero.mpr hcap) ψ hψ hcψ hψn
  refine ⟨R, hR, ?_⟩
  intro ρ hρ
  obtain ⟨hRn, hb⟩ := hbound ρ hρ
  refine ⟨hRn, ?_⟩
  have hv := vacancy_charge_eq_native d hd K hK hcap (sq_pos_of_pos hρ)
  have hf : density d (charge d hd K hK hcap) (ρ^2) =
      HarmonicMeasure.Heat.density d
        (HarmonicMeasure.Potential.canonicalCapacitaryMeasure d hd K hK) (ρ^2) := by
    funext x
    rw [charge_eq_canonical]
    rfl
  simpa only [hv, hf, W_eq_native] using hb


theorem proposition_3_2 (d : ℕ) (hd : 3 ≤ d) (u : ℝ) (hu : 0 < u) (hu1 : u < 1) :
  let m := (d-1 : ℕ); let A := (1+u/(m : ℝ))^m
  let C := ((m : ℝ)+1)/(m : ℝ)*(A-1); let θ := (1-u)*A
  D d ≤ (d : ℝ)-(C+θ)/(1+C+θ/2) ∧ D 3 ≤ 25/11 := by
  dsimp only
  constructor
  · simpa only [D_eq_native, HarmonicMeasure.Paper.refinedOpeningGap,
      HarmonicMeasure.Paper.refinedOpeningC, HarmonicMeasure.Paper.refinedOpeningTheta,
      HarmonicMeasure.Paper.refinedOpeningA] using
        HarmonicMeasure.Paper.refined_paraboloid_dimension_bound d hd u hu.le hu1.le
  · simpa only [D_eq_native] using
      HarmonicMeasure.Paper.dimension_three_le_twenty_five_elevenths


end PalomarHarmonic.Proofs

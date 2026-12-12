module

public import CodedHeatScales
public import HarmonicMeasure.Reduction.GeometricScalarReduction

@[expose] public section


/-! Integration of actual heat data with the geometric-to-scalar transport.
Only the two still-separate geometric results (annular trimming and minorant
numerator estimates) occur as explicit hypotheses. All heat asymptotics,
source properties, positive weights and cofinal scale choices are discharged
from the literal coded equilibrium measure. This conditional integration
lemma is not the final dimension theorem. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem coded_scalar_bound_of_geometric_estimates {I : Type*} [Fintype I] [Nonempty I]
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
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1)
    (hTrim : ∀ η : ℝ,0<η → ∃ C : ℝ,0≤C ∧ ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x in {x | C*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x<
          ‖rawHessian (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x‖},
        ψ x*(energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x+
          ‖rawHessian (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x‖))/logScale ρ≤η)
    (hNumerator : ∀ G B : ℝ → ℝ,Relaxation.IsMinorant (d-1) G B →
      ∀ ε : ℝ,0<ε → ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
        (∫ x,(ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)*
          B (curvature (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x))/logScale ρ≤ε) :
    (s : ℝ)≤(d : ℝ)-1+Relaxation.value (d-1) := by
  obtain ⟨r,hr,hPos,hData,hL,hW,hH⟩ :=
    exists_coded_heat_scales d S hd ν hcap hE hHalf p hp hp1 hLower hExact hs ψ hψ hcψ hψn hψle hψone
  let v : ℕ → Ambient d → ℝ := fun n => Annular.normalizedHeatVacancy d S ν [] ((r n)^2)
  let ℓ : ℕ → ℝ := fun n => logScale (r n)
  let u : ℝ := (s : ℝ)-(d : ℝ)+1
  have hu : 0≤u := by dsimp only [u];linarith only [hs]
  have H : AnalyticPrerequisites d v ψ ℓ u := by
    refine {
      smooth := fun n => (hData n).1
      positive := fun n => (hData n).2.1
      cutoff_smooth := hψ
      cutoff_compact := hcψ
      cutoff_range := fun x => ⟨hψn x,hψle x⟩
      weight_mass_positive := fun n => (hPos n).2.2
      trace_nonnegative := fun n x => ((hData n).2.2.1 x).le
      trace_integrable := fun n => (hData n).2.2.2.1
      trace_mass := fun n => (hData n).2.2.2.2
      scale_positive := fun n => (hPos n).2.1
      scale_diverges := hL
      weight_asymptotic := ?_
      normal_asymptotic := ?_
      trim := ?_
      minorant_numerators := ?_
    }
    · have hκ : (s : ℝ)-(d : ℝ)+2=1+u := by dsimp only [u];ring
      simpa only [hκ] using hW
    · intro ε hε
      exact hH ε hε
    · intro η hη
      obtain ⟨C,hC,hBad⟩ := hTrim η hη
      let A : ℕ → Set (Ambient d) := fun n =>
        {x | ‖rawHessian (v n) x‖≤C*energyWeight (v n) x}
      refine ⟨C,hC,A,?_,?_,?_⟩
      · intro n
        exact (isClosed_le (smooth_rawHessian_continuous d (v n) (hData n).1).norm
          (continuous_const.mul (smooth_energyWeight_continuous d (v n) (hData n).1 (hData n).2.1))).measurableSet
      · intro n x hx
        have hw : 0≤energyWeight (v n) x := pointWeight_nonnegative _ _ ((hData n).2.1 x)
        by_cases hpW : 0<energyWeight (v n) x
        · exact (div_le_iff₀ hpW).mpr hx
        · have hz : energyWeight (v n) x=0 := le_antisymm (le_of_not_gt hpW) hw
          rw [hz,div_zero]
          exact hC
      · have hb := hr.eventually hBad
        simpa only [A,Set.compl_setOf,not_le,v,ℓ] using hb
    · intro G B hB ε hε
      exact hr.eventually (hNumerator G B hB ε hε)
  have hBound := scalar_value_bound_of_analytic_prerequisites d hd v ψ ℓ u hu H
  dsimp only [u] at hBound
  linarith only [hBound]

end HarmonicMeasure.Heat

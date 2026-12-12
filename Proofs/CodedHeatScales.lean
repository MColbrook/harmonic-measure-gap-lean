module

public import CodedHeatDimension
public import CodedHeatSourceData

@[expose] public section


/-! A genuine cofinal tail of actual heat times has strictly positive
normalizing weight at every retained index. The heat asymptotics and all
smooth probability-source properties are supplied for those actual functions;
no dummy function or assumed heat-limit field is used. -/
noncomputable section
open Filter MeasureTheory Set Real
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Contact HarmonicMeasure.SelfSimilar
open scoped Topology ENNReal InnerProductSpace ContDiff NNReal
namespace HarmonicMeasure.Heat

theorem exists_coded_heat_scales {I : Type*} [Fintype I] [Nonempty I]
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
    (hψn : ∀ x,0≤ψ x) (hψle : ∀ x,ψ x≤1) (hψone : ∀ y∈S.attractor,∀ᶠ x in 𝓝 y,ψ x=1) :
    ∃ r : ℕ → ℝ,Tendsto r atTop (𝓝[>] (0 : ℝ)) ∧
      (∀ n,0<r n ∧ 0<logScale (r n) ∧
        0<totalWeight volume (fun x => ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] ((r n)^2)) x)) ∧
      (∀ n,let v := Annular.normalizedHeatVacancy d S ν [] ((r n)^2)
        ContDiff ℝ ∞ v ∧ (∀ x,0<v x) ∧ (∀ x,0<hessianTrace v x) ∧
          Integrable (hessianTrace v) volume ∧ (∫ x,hessianTrace v x)=1) ∧
      Tendsto (fun n => logScale (r n)) atTop atTop ∧
      Tendsto (fun n =>
        totalWeight volume (fun x => ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] ((r n)^2)) x)/logScale (r n))
        atTop (𝓝 ((s : ℝ)-(d : ℝ)+2)) ∧
      (∀ ε : ℝ,0<ε → ∀ᶠ n in atTop,
        (s : ℝ)-(d : ℝ)+1-ε≤
          (∫ x,ψ x*normalSecond (rawHessian (Annular.normalizedHeatVacancy d S ν [] ((r n)^2)) x)
            (gradient (Annular.normalizedHeatVacancy d S ν [] ((r n)^2)) x))/logScale (r n)) := by
  have hHeat := coded_heat_dimension d S hd ν hcap hE hHalf p hp hp1 hLower hExact hs ψ hψ hcψ hψn hψle hψone
  have hκ : 0<(s : ℝ)-(d : ℝ)+2 := by linarith only [hs]
  have hScale : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<logScale ρ := logScale_tendsto.eventually (eventually_gt_atTop 0)
  have hWeight : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),
      0<(∫ x,ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x)/logScale ρ :=
    hHeat.1.eventually (lt_mem_nhds hκ)
  have hGood : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ),0<ρ ∧ 0<logScale ρ ∧
      0<totalWeight volume (fun x => ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] (ρ^2)) x) := by
    filter_upwards [self_mem_nhdsWithin,hScale,hWeight] with ρ hρ hL hW
    refine ⟨hρ,hL,?_⟩
    exact (by simpa only [zero_mul,totalWeight] using (lt_div_iff₀ hL).mp hW)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smallRadius_tendsto_zeroWithin.eventually hGood)
  let r : ℕ → ℝ := fun n => smallRadius (n+N)
  have hr : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
    smallRadius_tendsto_zeroWithin.comp (tendsto_add_atTop_nat N)
  have hEvery : ∀ n,0<r n ∧ 0<logScale (r n) ∧
      0<totalWeight volume (fun x => ψ x*energyWeight (Annular.normalizedHeatVacancy d S ν [] ((r n)^2)) x) :=
    fun n => hN (n+N) (Nat.le_add_left N n)
  refine ⟨r,hr,hEvery,?_,logScale_tendsto.comp hr,hHeat.1.comp hr,?_⟩
  · intro n
    exact coded_root_heat_source_data d S hd ν hcap hE (sq_pos_of_pos (hEvery n).1)
  · intro ε hε
    exact hr.eventually (hHeat.2 ε hε)

end HarmonicMeasure.Heat

module

public import RegularizedLogIntegral
public import RootSobolevMultiplier

@[expose] public section


/-! Actual compact-test Green identity without a support assumption on the
other smooth function. Reuses the attributed MIT Akman weak-gradient
integration-by-parts proof on the compact coordinate derivatives of the test. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped Topology ContDiff InnerProductSpace
namespace HarmonicMeasure.Contact

theorem integral_mul_compact_hessianTrace (d : ℕ) (u ψ : Ambient d → ℝ)
    (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => u x*hessianTrace ψ x) ∧
      Integrable (fun x => inner ℝ (gradient u x) (gradient ψ x)) ∧
      (∫ x,u x*hessianTrace ψ x)= -(∫ x,inner ℝ (gradient u x) (gradient ψ x)) := by
  have hgψ := smooth_gradient d ψ hψ
  have hcgψ := BMCompactCapacityV2.gradient_hasCompactSupport hcψ
  let L : Fin d → Ambient d → ℝ := fun i x => u x*gradient (fun y => gradient ψ y i) x i
  let R : Fin d → Ambient d → ℝ := fun i x => gradient u x i*gradient ψ x i
  have hcoord (i : Fin d) := BMCompactPDE.hasWeakGradientOn_of_contDiffOn isOpen_univ hu.contDiffOn
    (fun x => gradient ψ x i)
    (show BMCompactPDE.SmoothTest univ (fun x => gradient ψ x i) from
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hgψ,
        hcgψ.comp_left (g := fun a : Ambient d => a i) (by simp),subset_univ _⟩) i
  have hLi (i : Fin d) : Integrable (L i) := by simpa only [Measure.restrict_univ] using (hcoord i).1
  have hRi (i : Fin d) : Integrable (R i) := by simpa only [Measure.restrict_univ] using (hcoord i).2.1
  have hEq (i : Fin d) : (∫ x,L i x)= -(∫ x,R i x) := by
    simpa only [Measure.restrict_univ] using (hcoord i).2.2
  have hsumL : Integrable (fun x => ∑ i : Fin d,L i x) :=
    integrable_finsetSum Finset.univ (fun i _ => hLi i)
  have hsumR : Integrable (fun x => ∑ i : Fin d,R i x) :=
    integrable_finsetSum Finset.univ (fun i _ => hRi i)
  have hLpoint (x : Ambient d) : (∑ i : Fin d,L i x)=u x*hessianTrace ψ x := by
    have ht := BMCompactPDE.classicalDivergence_eq_sum_gradient_coordinates
      (hgψ.differentiable (by simp) x)
    change (∑ i : Fin d,u x*gradient (fun y => gradient ψ y i) x i)=_
    rw [←Finset.mul_sum,←ht]
    rfl
  have hRpoint (x : Ambient d) : (∑ i : Fin d,R i x)=inner ℝ (gradient u x) (gradient ψ x) := by
    simp only [R,PiLp.inner_apply,Real.inner_apply]
  refine ⟨hsumL.congr (ae_of_all _ hLpoint),hsumR.congr (ae_of_all _ hRpoint),?_⟩
  calc
    _ = ∑ i : Fin d,∫ x,L i x := by
      rw [←integral_finsetSum Finset.univ (fun i _ => hLi i)]
      exact integral_congr_ae (ae_of_all _ (fun x => (hLpoint x).symm))
    _ = -(∑ i : Fin d,∫ x,R i x) := by simp_rw [hEq];exact Finset.sum_neg_distrib _
    _ = _ := by
      rw [←integral_finsetSum Finset.univ (fun i _ => hRi i)]
      congr 1
      exact integral_congr_ae (ae_of_all _ hRpoint)

theorem compact_hessianTrace_self_adjoint (d : ℕ) (u ψ : Ambient d → ℝ)
    (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    Integrable (fun x => ψ x*hessianTrace u x) ∧
      Integrable (fun x => u x*hessianTrace ψ x) ∧
      (∫ x,ψ x*hessianTrace u x)=∫ x,u x*hessianTrace ψ x := by
  have hsecond := integral_mul_compact_hessianTrace d u ψ hu hψ hcψ
  have hfirst := BMCompactPDE.integral_inner_gradient_eq_neg_divergence isOpen_univ
    (F := gradient u) (fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (smooth_gradient d u hu)).contDiffOn)
    (φ := ψ) ⟨hψ,hcψ,subset_univ _⟩
  simp only [Measure.restrict_univ] at hfirst
  have hdiv (x : Ambient d) : BMCompactPDE.coordinateDivergence (gradient u) x=hessianTrace u x := by
    change (∑ i : Fin d,gradient (fun y => gradient u y i) x i)=_
    rw [←BMCompactPDE.classicalDivergence_eq_sum_gradient_coordinates
      ((smooth_gradient d u hu).differentiable (by simp) x)]
    rfl
  have hprod (x : Ambient d) : BMCompactPDE.coordinateDivergence (gradient u) x*ψ x=
      ψ x*hessianTrace u x := by rw [hdiv];exact mul_comm _ _
  have hI : Integrable (fun x => ψ x*hessianTrace u x) :=
    hfirst.2.1.congr (ae_of_all _ hprod)
  have hEq : (∫ x,inner ℝ (gradient u x) (gradient ψ x))= -(∫ x,ψ x*hessianTrace u x) := by
    calc
      _ = -(∫ x,BMCompactPDE.coordinateDivergence (gradient u) x*ψ x) := hfirst.2.2
      _ = _ := by
        congr 1
        exact integral_congr_ae (ae_of_all _ hprod)
  refine ⟨hI,hsecond.1,?_⟩
  linarith [hsecond.2.2]

end HarmonicMeasure.Contact

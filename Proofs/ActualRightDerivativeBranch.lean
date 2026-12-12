module

public import BranchDifferential
public import RadiusRightDerivative

@[expose] public section


/-! The smooth maximizing branch identifies the genuine right derivative
of Q on a neighbourhood. Thus its differentiated norm-gradient is a
statement about Q itself, including the literal Ioi right derivative. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

theorem exists_actual_rightDeriv_mixed_derivative (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hv : ContDiff ℝ ∞ v) (r : ℝ) (hr : 0<r) (x : Ambient (m+1)) (hpos : 0<v x)
    (hx : x ∈ interiorContactSet (m+1) v r) (htrace : ∀ z, 0<hessianTrace v z)
    (b : OrthonormalBasis (Fin (m+1)) ℝ (Ambient (m+1)))
    (hb : b 0 = normalMap (m+1) v x) :
    ∃ a : Ambient (m+1),
      HasDerivAt (radiusRightDerivative (m+1) v (contactMap (m+1) v r x))
        (inner ℝ (normalMap (m+1) v x) (rawHessian v x a)) r ∧
      contactJacobian (m+1) v r x *
        deriv (radiusRightDerivative (m+1) v (contactMap (m+1) v r x)) r =
        energyWeight v x * mixedJacobian (normalizedTangentMatrix m v x b)
          (normalizedMixedVector m v x b) (normalizedNormalCurvature m v x)
            (normalizedRadius m v r x) := by
  obtain ⟨χ,a,hχr,hχC,hχD,hMax,hEq,hG,hMixed⟩ :=
    exists_actual_branch_mixed_derivative m v hv r hr x hpos hx htrace b hb
  let y := contactMap (m+1) v r x
  have hQ : ContDiffAt ℝ 1 (fun s : ℝ => ballMaximum (m+1) v s y) r :=
    (actual_ballMaximum_radius_contDiffAt m v hv r hr x hpos hx htrace).of_le (by simp)
  have hSmooth := hQ.eventually (by simp)
  have hEqual : radiusRightDerivative (m+1) v y =ᶠ[𝓝 r] (fun s => ‖gradient v (χ s)‖) := by
    filter_upwards [hMax,hSmooth] with s hs hqs
    have hDiff := hqs.differentiableAt (by simp)
    have hDeriv := ballMaximum_active_radius_deriv (m+1) (by omega) v hv s hs.1 y (χ s)
      hs.2.1 hs.2.2 (fun z _ => htrace z) hDiff
    have hRight := hDiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi s)
    change radiusRightDerivative (m+1) v y s = ‖gradient v (χ s)‖
    change derivWithin (fun t : ℝ => ballMaximum (m+1) v t y) (Ioi s) s = _
    rw [hRight, hDeriv]
  have hActual := hG.congr_of_eventuallyEq hEqual
  refine ⟨a,hActual,?_⟩
  rw [hActual.deriv, ← hG.deriv]
  exact hMixed

end HarmonicMeasure.Contact

module

public import HarmonicMeasure.Reduction.CurvatureMean

@[expose] public section


noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology

namespace HarmonicMeasure.Reduction

theorem pointCurvature_abs_le_of_hessianRatio (d : ℕ)
    (v : ℝ) (a : Ambient d) (H : Ambient d →L[ℝ] Ambient d)
    (hv : 0 < v) (C : ℝ) (hC : 0 ≤ C)
    (hRatio : ‖H‖ / pointWeight v a ≤ C) :
    |pointCurvature v a H| ≤ ((d : ℝ) + 1) * C := by
  by_cases ha : 0 < ‖a‖
  · have hW := pointWeight_pos v a hv ha
    have hH := (div_le_iff₀ hW).mp hRatio
    have hB := weightedCurvature_abs_le d (EuclideanSpace.basisFun (Fin d) ℝ) v a H hv
    have hprod : pointWeight v a * |pointCurvature v a H| ≤
        (((d : ℝ) + 1) * C) * pointWeight v a := by
      calc
        _ ≤ ((d : ℝ) + 1) * ‖H‖ := hB
        _ ≤ ((d : ℝ) + 1) * (C * pointWeight v a) :=
          mul_le_mul_of_nonneg_left hH (by positivity)
        _ = _ := by ring
    calc
      |pointCurvature v a H| =
          (pointWeight v a * |pointCurvature v a H|) / pointWeight v a := by
        field_simp [hW.ne']
      _ ≤ ((((d : ℝ) + 1) * C) * pointWeight v a) / pointWeight v a :=
        div_le_div_of_nonneg_right hprod hW.le
      _ = ((d : ℝ) + 1) * C := by field_simp [hW.ne']
  · rw [pointCurvature, if_neg ha, abs_zero]
    positivity

def curvatureProbability (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hZ : 0 < totalWeight volume (fun x => ψ x * energyWeight v x)) : ProbabilityMeasure ℝ :=
  weightedProbability volume (fun x => ψ x * energyWeight v x) (curvature v)
    (fun x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos x)))
    (cutoff_weight_integrable d v ψ hv hpos hψ hsupp) hZ
    (smooth_curvature_measurable d v hv hpos)

theorem curvatureProbability_toMeasure (d : ℕ) (v ψ : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (hpos : ∀ x, 0 < v x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hZ : 0 < totalWeight volume (fun x => ψ x * energyWeight v x)) :
    (curvatureProbability d v ψ hv hpos hψ hsupp hψ0 hZ : Measure ℝ) =
      weightedLaw volume (fun x => ψ x * energyWeight v x) (curvature v) := rfl

theorem actual_geometric_trim_implies_UI (d : ℕ)
    (v : ℕ → Ambient d → ℝ) (ψ : Ambient d → ℝ)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hpos : ∀ n x, 0 < v n x)
    (hψ : Continuous ψ) (hsupp : HasCompactSupport ψ) (hψ0 : ∀ x, 0 ≤ ψ x)
    (hZ : ∀ n, 0 < totalWeight volume (fun x => ψ x * energyWeight (v n) x))
    (ℓ : ℕ → ℝ) (hℓ : ∀ n, 0 < ℓ n) (κ : ℝ) (hκ : 0 < κ)
    (hZlim : Tendsto (fun n => totalWeight volume (fun x => ψ x * energyWeight (v n) x) / ℓ n)
      atTop (𝓝 κ))
    (htrim : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℕ → Set (Ambient d),
      (∀ n, MeasurableSet (A n)) ∧
      (∀ n, ∀ x ∈ A n, ‖rawHessian (v n) x‖ / energyWeight (v n) x ≤ C) ∧
      ∀ᶠ n in atTop,
        (∫ x in (A n)ᶜ, ψ x * (energyWeight (v n) x + ‖rawHessian (v n) x‖)) / ℓ n ≤ η) :
    FirstMomentTailUI (fun n =>
      curvatureProbability d (v n) ψ (hv n) (hpos n) hψ hsupp hψ0 (hZ n)) := by
  apply normalized_trim_implies_firstMomentTailUI (fun _ => volume)
    (fun n x => ψ x * energyWeight (v n) x) (fun n => curvature (v n))
    (fun n x => ψ x * (energyWeight (v n) x + ‖rawHessian (v n) x‖))
    (fun n x => mul_nonneg (hψ0 x) (pointWeight_nonnegative _ _ (hpos n x)))
    (fun n => (hψ.mul (smooth_energyWeight_continuous d (v n) (hv n) (hpos n))).measurable)
    (fun n => cutoff_weight_integrable d (v n) ψ (hv n) (hpos n) hψ hsupp)
    hZ (fun n => smooth_curvature_measurable d (v n) (hv n) (hpos n))
    ((d : ℝ) + 1) (by positivity) ?_ ?_ ℓ hℓ κ hκ hZlim ?_
  · intro n
    exact (hψ.mul ((smooth_energyWeight_continuous d (v n) (hv n) (hpos n)).add
      (smooth_rawHessian_continuous d (v n) (hv n)).norm)).integrable_of_hasCompactSupport
        hsupp.mul_right
  · intro n x
    have hB := weightedCurvature_abs_le d (EuclideanSpace.basisFun (Fin d) ℝ)
      (v n x) (gradient (v n) x) (rawHessian (v n) x) (hpos n x)
    change (ψ x * pointWeight (v n x) (gradient (v n) x)) *
      |pointCurvature (v n x) (gradient (v n) x) (rawHessian (v n) x)| ≤
        ((d : ℝ) + 1) * (ψ x * (pointWeight (v n x) (gradient (v n) x) + ‖rawHessian (v n) x‖))
    calc
      _ = ψ x * (pointWeight (v n x) (gradient (v n) x) *
        |pointCurvature (v n x) (gradient (v n) x) (rawHessian (v n) x)|) := by ring
      _ ≤ ψ x * (((d : ℝ) + 1) * ‖rawHessian (v n) x‖) := mul_le_mul_of_nonneg_left hB (hψ0 x)
      _ = ((d : ℝ) + 1) * (ψ x * ‖rawHessian (v n) x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (by linarith [pointWeight_nonnegative (v n x) (gradient (v n) x) (hpos n x)])
        (hψ0 x)) (by positivity)
  · intro η hη
    obtain ⟨C, hC, A, hA, hratio, hbad⟩ := htrim η hη
    refine ⟨((d : ℝ) + 1) * C, by positivity, A, hA, ?_, hbad⟩
    intro n x hx
    exact pointCurvature_abs_le_of_hessianRatio d (v n x) (gradient (v n) x)
      (rawHessian (v n) x) (hpos n x) C hC (hratio n x hx)

end HarmonicMeasure.Reduction


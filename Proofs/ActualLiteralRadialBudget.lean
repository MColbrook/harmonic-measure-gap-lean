module

public import ActualWeightedJUpper

@[expose] public section


/-! On the actual endpoint X<=2, the continuation used in the global F
argument is identified with the original literal cutoff weight. The sole
possible endpoint z=2 is discarded only as a Lebesgue null singleton. -/
noncomputable section
open Set Filter MeasureTheory
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

def literalActualRadialIntegrand (m : ℕ) (v : Ambient (m+1) → ℝ) (G : ℝ → ℝ) (ε : ℝ)
    (x : Ambient (m+1)) (z : ℝ) : ℝ :=
  radialIntegrand (actualRadialJ m v x z) (actualRadialM m v x z)
    (Relaxation.cutoffWeight G ε z) (deriv (Relaxation.cutoffWeight G ε) z) z

theorem fullCutoffWeight_eq_literal_below_two (G : ℝ → ℝ) (ε : ℝ) {z : ℝ} (hz : z≤2) :
    fullCutoffWeight G ε z=Relaxation.cutoffWeight G ε z := by
  simp only [fullCutoffWeight,continuedRadialWeight,if_neg (not_lt.mpr hz),Relaxation.cutoffWeight]

theorem fullCutoffWeight_deriv_eq_literal_below_two (G : ℝ → ℝ) (ε : ℝ) {z : ℝ} (hz : z<2) :
    deriv (fullCutoffWeight G ε) z=deriv (Relaxation.cutoffWeight G ε) z := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [Iio_mem_nhds hz] with w hw
  exact fullCutoffWeight_eq_literal_below_two G ε hw.le

theorem actual_radialIntegral_eq_literal (m : ℕ) (v : Ambient (m+1) → ℝ)
    (hpos : ∀ x,0<v x) (G : ℝ → ℝ) (ε : ℝ) (x : Ambient (m+1)) :
    (∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,actualRadialIntegrand m v G ε x z)=
      ∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,literalActualRadialIntegrand m v G ε x z := by
  have hX := normalizedContactEndpoint_nonnegative m v hpos x
  have hX2 : normalizedContactEndpoint m v x≤2 := min_le_left _ _
  apply intervalIntegral.integral_congr_ae
  have hne : ∀ᵐ z : ℝ ∂volume,z≠2 := by simp [ae_iff]
  filter_upwards [hne] with z hn hz
  rw [uIoc_of_le hX] at hz
  have hz2 : z<2 := lt_of_le_of_ne (hz.2.trans hX2) hn
  unfold actualRadialIntegrand literalActualRadialIntegrand
  rw [fullCutoffWeight_eq_literal_below_two G ε hz2.le,
    fullCutoffWeight_deriv_eq_literal_below_two G ε hz2]

theorem actual_literal_weighted_j_upper_budget (m : ℕ) (ψ : Ambient (m+1) → ℝ)
    (hψ : ContDiff ℝ 1 ψ) (hψCompact : HasCompactSupport ψ) (hψ0 : ∀ x,0≤ψ x)
    (U : ℝ) (hU : 0≤U) (hψU : ∀ x,|ψ x|≤U)
    {G : ℝ → ℝ} (hG : Relaxation.IsWeight G) {ε : ℝ} (hε : 0<ε) (hε1 : ε<1)
    (P a b M H : ℝ) (hP : 0<P) (ha : 0<a) (hb : 0<b) (hM : 0≤M) (hH : 0≤H) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : Ambient (m+1) → ℝ), ContDiff ℝ ∞ v →
      (∀ x,0<v x) → (∀ x,0<hessianTrace v x) → (∀ x,v x≤P) →
      (∀ x∈cutoffTransitionRegion (m+1) ψ,
        a≤v x ∧ b≤‖gradient v x‖ ∧ ‖gradient v x‖≤M ∧ ‖rawHessian v x‖≤H) →
      Integrable (fun x => ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        literalActualRadialIntegrand m v G ε x z)) ∧
      (∫ x, ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        literalActualRadialIntegrand m v G ε x z))≤(P*(2*G 2))*(∫ y,ψ y)+C := by
  obtain ⟨C,hC,hAll⟩ := actual_weighted_j_upper_budget m ψ hψ hψCompact hψ0 U hU hψU hG hε hε1 P a b M H hP ha hb hM hH
  refine ⟨C,hC,?_⟩
  intro v hv hpos htrace hbound hExterior
  have heq : (fun x => ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
      actualRadialIntegrand m v G ε x z))=
      (fun x => ψ x*energyWeight v x*(∫ z in (0 : ℝ)..normalizedContactEndpoint m v x,
        literalActualRadialIntegrand m v G ε x z)) := by
    funext x
    rw [actual_radialIntegral_eq_literal m v hpos G ε x]
  rw [←heq]
  exact hAll v hv hpos htrace hbound hExterior

end HarmonicMeasure.Contact

module

public import PolynomialHeatSmooth
public import FullJetCompactness

@[expose] public section


/-! Positive-time actual heat families have uniform actual C3 bounds and
compact C2 jets. The only function inputs are measurability and one genuine
common polynomial bound; compactness is a proved conclusion. -/
noncomputable section
open Filter MeasureTheory Metric Set
open HarmonicMeasure.Reduction
open scoped ENNReal NNReal Topology ContDiff BoundedContinuousFunction
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem polynomial_heat_uniform_C3_bound (d : ℕ) [NeZero d]
    (P : ℕ) (C δ T R : ℝ) (hC : 0≤C) (hδ : 0<δ) (hδT : δ≤T) (hR : 0≤R) :
    ∃ B : ℝ,0<B ∧ ∀ (f : Ambient d → ℝ),Measurable f →
      (∀ y,‖f y‖≤C*(1+‖y‖)^P) → ∀ t : ℝ,δ≤t → t≤T →
        ∀ x : Ambient d,‖x‖≤R → ∀ n : ℕ,n≤3 →
          ‖iteratedFDeriv ℝ n (heatConvolution d f t) x‖≤B := by
  obtain ⟨B,hB,hAll⟩ := polynomial_heat_derivative_integrals_bounded d P C δ T R hC hδ hδT hR
  refine ⟨B,hB,?_⟩
  intro f hf hbound t hδt htT x hx n hn
  rw [polynomial_heat_iteratedFDeriv_eq d f hf P C hC hbound t (hδ.trans_le hδt) n hn]
  exact (hAll f hf hbound n hn t hδt htT x hx).2

theorem polynomial_heat_secondJet_compact_closure (d : ℕ) [NeZero d] {ι : Type*}
    (f : ι → Ambient d → ℝ) (hf : ∀ i,Measurable (f i))
    (P : ℕ) (C : ℝ) (hC : 0≤C) (hbound : ∀ i y,‖f i y‖≤C*(1+‖y‖)^P)
    (δ T : ℝ) (hδ : 0<δ) (hδT : δ≤T) (t : ι → ℝ)
    (ht : ∀ i,t i∈Icc δ T) (U K : Set (Ambient d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (R : ℝ) (hR : 0≤R) (hUR : ∀ x∈U,‖x‖≤R) :
    IsCompact (closure (range (fun i => compactRestriction K hK
      (actualC2Jet (heatConvolution d (f i) (t i)))
      ((actualC2Jet_continuousOn (heatConvolution d (f i) (t i)) U hU
        (polynomial_heat_contDiff_three d (f i) (hf i) P C hC (hbound i) (t i)
          (hδ.trans_le (ht i).1)).contDiffOn).mono hKU)))) := by
  obtain ⟨B,hB,hAll⟩ := polynomial_heat_uniform_C3_bound d P C δ T R hC hδ hδT hR
  apply actual_C3_secondJet_compact_closure
    (fun i => heatConvolution d (f i) (t i)) U K hU hK hKU
    (fun i => (polynomial_heat_contDiff_three d (f i) (hf i) P C hC (hbound i) (t i)
      (hδ.trans_le (ht i).1)).contDiffOn) B hB.le
  intro i x hx n hn
  exact hAll (f i) (hf i) (hbound i) (t i) (ht i).1 (ht i).2 x (hUR x hx) n hn

end HarmonicMeasure.Annular

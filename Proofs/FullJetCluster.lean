module

public import FullJetCompactness
public import JetLimitRegularity

@[expose] public section


/-! A compact limit of actual full C2 jets determines a genuine local C2
function. The larger compact carrier supplies an open neighbourhood of the
region used for trimming; no regularity of the limit is assumed. -/
noncomputable section
open Filter Set
open scoped ContDiff Topology BoundedContinuousFunction
namespace HarmonicMeasure.Annular
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def extendFullJet (K : Set E) (J : K →ᵇ FullC2Jet E) (x : E) : FullC2Jet E := by
  classical
  exact if hx : x∈K then J ⟨x,hx⟩ else 0

theorem extendFullJet_on_core (K : Set E) (J : K →ᵇ FullC2Jet E) (x : K) :
    extendFullJet K J x=J x := by simp [extendFullJet,x.property]

theorem extendFullJet_continuousOn (K : Set E) (J : K →ᵇ FullC2Jet E) :
    ContinuousOn (extendFullJet K J) K := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert J.continuous using 1
  funext x
  exact extendFullJet_on_core K J x

theorem uniform_full_jets_of_BCF_limit (K : Set E) (hK : IsCompact K)
    (f : ℕ → E → ℝ) (hf : ∀ n,ContinuousOn (actualC2Jet (f n)) K)
    (J : K →ᵇ FullC2Jet E)
    (hJ : Tendsto (fun n => compactRestriction K hK (actualC2Jet (f n)) (hf n)) atTop (𝓝 J)) :
    TendstoUniformlyOn (fun n => actualC2Jet (f n)) (extendFullJet K J) atTop K := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  convert (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hJ) using 1
  · rfl
  · funext x
    exact extendFullJet_on_core K J x

theorem full_jet_cluster_is_actual_C2 (K U : Set E) (hU : IsOpen U) (hUK : U⊆K)
    (f : ℕ → E → ℝ) (hf : ∀ n,ContDiffOn ℝ 2 (f n) U)
    (J : K →ᵇ FullC2Jet E)
    (hJ : TendstoUniformlyOn (fun n => actualC2Jet (f n)) (extendFullJet K J) atTop K) :
    let v : E → ℝ := fun x => (extendFullJet K J x).1
    ContDiffOn ℝ 2 v U ∧ EqOn (fderiv ℝ v) (fun x => (extendFullJet K J x).2.1) U ∧
      EqOn (fderiv ℝ (fderiv ℝ v)) (fun x => (extendFullJet K J x).2.2) U := by
  dsimp only
  have h0 := uniformContinuous_fst.comp_tendstoUniformlyOn (hJ.mono hUK)
  have h1 := uniformContinuous_fst.comp_tendstoUniformlyOn
    (uniformContinuous_snd.comp_tendstoUniformlyOn (hJ.mono hUK))
  have h2 := uniformContinuous_snd.comp_tendstoUniformlyOn
    (uniformContinuous_snd.comp_tendstoUniformlyOn (hJ.mono hUK))
  exact local_C2_of_uniform_derivative_jets f (fun x => (extendFullJet K J x).1)
    (fun x => (extendFullJet K J x).2.1) (fun x => (extendFullJet K J x).2.2) U hU hf
    (fun x hx => h0.tendsto_at hx) h1 h2
    (((extendFullJet_continuousOn K J).mono hUK).snd.snd)

end HarmonicMeasure.Annular

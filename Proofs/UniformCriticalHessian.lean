module

public import CriticalHessianConvergence
public import JetHessianBridge
public import Mathlib.Topology.Sequences

@[expose] public section


/-! Uniform small-gradient Hessian loss for actual local C3 families.
Arzela-Ascoli and genuine C2 cluster reconstruction discharge compactness;
no compact-family or positive-limit assumption is inserted. -/
noncomputable section
open Filter MeasureTheory Set Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Annular
open scoped ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace HarmonicMeasure.Contact
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 10
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

theorem uniform_smallGradientHessian_of_uniform_C3 (d : ℕ) {ι : Type*}
    (f : ι → Ambient d → ℝ) (U K : Set (Ambient d))
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hf : ∀ i,ContDiffOn ℝ 3 (f i) U) (B : ℝ) (hB : 0≤B)
    (hBound : ∀ i x,x∈U → ∀ n : ℕ,n≤3 → ‖iteratedFDeriv ℝ n (f i) x‖≤B) :
    ∀ ε : ℝ,0<ε → ∃ β : ℝ,0<β ∧ ∀ i,smallGradientHessianIntegral d (f i) K β≤ε := by
  obtain ⟨r,hr,hRU⟩ := hK.exists_cthickening_subset_open hU hKU
  let L : Set (Ambient d) := cthickening r K
  let V : Set (Ambient d) := thickening r K
  have hL : IsCompact L := hK.cthickening
  have hV : IsOpen V := isOpen_thickening
  have hKV : K⊆V := self_subset_thickening hr _
  have hVL : V⊆L := thickening_subset_cthickening _ _
  have hVU : V⊆U := hVL.trans hRU
  intro ε hε
  by_contra hNo
  push_neg at hNo
  let β : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hβp (n : ℕ) : 0<β n := by dsimp [β];positivity
  have hβ : Tendsto β atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose i hi using (fun n => hNo (β n) (hβp n))
  have hc := actual_C3_secondJet_compact_closure (fun n => f (i n)) U L hU hL hRU
    (fun n => hf (i n)) B hB (fun n => hBound (i n))
  obtain ⟨J,_hJ,φ,hφ,hLim⟩ := hc.tendsto_subseq
    (fun n => subset_closure (mem_range_self n))
  have hJet := uniform_full_jets_of_BCF_limit L hL (fun n => f (i (φ n)))
    (fun n => (actualC2Jet_continuousOn (f (i (φ n))) U hU (hf (i (φ n)))).mono hRU) J hLim
  let g : Ambient d → ℝ := fun x => (extendFullJet L J x).1
  have hFn (n : ℕ) : ContDiffOn ℝ 2 (f (i (φ n))) V :=
    ((hf (i (φ n))).of_le (by norm_num)).mono hVU
  obtain ⟨hg,hDg,hDDg⟩ := full_jet_cluster_is_actual_C2 L V hV hVL
    (fun n => f (i (φ n))) hFn J hJet
  have hGrad (x : Ambient d) (hx : x∈K) :
      Tendsto (fun n => gradient (f (i (φ n))) x) atTop (𝓝 (gradient g x)) := by
    apply gradient_tendsto_of_fderiv
    rw [hDg (hKV hx)]
    exact (hJet.tendsto_at (hVL (hKV hx))).snd_nhds.fst_nhds
  have hHess (x : Ambient d) (hx : x∈K) :
      Tendsto (fun n => rawHessian (f (i (φ n))) x) atTop (𝓝 (rawHessian g x)) := by
    apply rawHessian_tendsto_of_nested d _ g x
      (fun n => (hFn n x (hKV hx)).contDiffAt (hV.mem_nhds (hKV hx)))
      ((hg x (hKV hx)).contDiffAt (hV.mem_nhds (hKV hx)))
    rw [hDDg (hKV hx)]
    exact (hJet.tendsto_at (hVL (hKV hx))).snd_nhds.snd_nhds
  have hHB (n : ℕ) (x : Ambient d) (hx : x∈K) : ‖rawHessian (f (i (φ n))) x‖≤B := by
    rw [rawHessian_norm_eq_nested d _ x ((hFn n x (hKV hx)).contDiffAt (hV.mem_nhds (hKV hx)))]
    exact (nested_derivative_norms_le_of_iterated _ x B (hBound (i (φ n)) x (hKU hx))).2.2.1
  have hLoss := smallGradientHessian_tendsto_zero_of_local_C2_convergence d
    (fun n => f (i (φ n))) g V K hV hK hKV hg B hB hHB hGrad hHess
    (fun n => β (φ n)) (hβ.comp hφ.tendsto_atTop)
  obtain ⟨n,hn⟩ := Filter.Eventually.exists ((tendsto_order.mp hLoss).2 ε hε)
  linarith [hi (φ n)]

end HarmonicMeasure.Contact

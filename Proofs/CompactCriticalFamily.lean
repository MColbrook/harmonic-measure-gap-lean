module

public import CriticalLossConvergence
public import Mathlib.Topology.Sequences

@[expose] public section


/-! Uniform small-gradient Hessian/energy loss for a genuine compact local
C2 family. Common positive lower and finite derivative bounds are derived
from actual compactness. No critical-null, uniform-loss or desired spatial
budget hypothesis is assumed. The limiting function need only be C2 on the
open annular domain, not globally smooth or strictly subharmonic. -/
noncomputable section
open Filter MeasureTheory Set
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace
namespace HarmonicMeasure.Contact

universe u
variable {Θ : Type u} [MetricSpace Θ] [CompactSpace Θ]

theorem compact_actual_C2_jets_bounds (d : ℕ) (F : Θ → Ambient d → ℝ)
    (K : Set (Ambient d)) (hK : IsCompact K)
    (h₀ : Continuous (fun p : Θ × K => F p.1 p.2))
    (h₁ : Continuous (fun p : Θ × K => gradient (F p.1) p.2))
    (h₂ : Continuous (fun p : Θ × K => rawHessian (F p.1) p.2))
    (hpos : ∀ θ x,x∈K → 0<F θ x) :
    ∃ a M H : ℝ,0<a ∧ 0≤M ∧ 0≤H ∧
      (∀ θ x,x∈K → a≤F θ x) ∧ (∀ θ x,x∈K → ‖gradient (F θ) x‖≤M) ∧
      ∀ θ x,x∈K → ‖rawHessian (F θ) x‖≤H := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  by_cases hn : Nonempty (Θ × K)
  · letI := hn
    obtain ⟨p,hp,hMin⟩ := (isCompact_univ : IsCompact (univ : Set (Θ × K))).exists_isMinOn univ_nonempty h₀.continuousOn
    obtain ⟨q,hq,hG⟩ := (isCompact_univ : IsCompact (univ : Set (Θ × K))).exists_isMaxOn univ_nonempty h₁.norm.continuousOn
    obtain ⟨r,hr,hH⟩ := (isCompact_univ : IsCompact (univ : Set (Θ × K))).exists_isMaxOn univ_nonempty h₂.norm.continuousOn
    refine ⟨F p.1 p.2,‖gradient (F q.1) q.2‖+1,‖rawHessian (F r.1) r.2‖+1,
      hpos p.1 p.2 p.2.2,by positivity,by positivity,?_,?_,?_⟩
    · intro θ x hx
      exact hMin (mem_univ ((θ,⟨x,hx⟩) : Θ × K))
    · intro θ x hx
      exact (hG (mem_univ ((θ,⟨x,hx⟩) : Θ × K))).trans (by linarith)
    · intro θ x hx
      exact (hH (mem_univ ((θ,⟨x,hx⟩) : Θ × K))).trans (by linarith)
  · refine ⟨1,0,0,by norm_num,le_rfl,le_rfl,?_,?_,?_⟩
    all_goals intro θ x hx;exact False.elim (hn ⟨(θ,⟨x,hx⟩)⟩)

theorem compact_local_C2_family_uniform_small_gradient_loss (d : ℕ) (F : Θ → Ambient d → ℝ)
    (U K : Set (Ambient d)) (hU : IsOpen U) (hK : IsCompact K) (hKU : K⊆U)
    (hF : ∀ θ,ContDiffOn ℝ 2 (F θ) U)
    (h₀ : Continuous (fun p : Θ × K => F p.1 p.2))
    (h₁ : Continuous (fun p : Θ × K => gradient (F p.1) p.2))
    (h₂ : Continuous (fun p : Θ × K => rawHessian (F p.1) p.2))
    (hpos : ∀ θ x,x∈K → 0<F θ x) :
    ∀ ε : ℝ,0<ε → ∃ β : ℝ,0<β ∧ ∀ θ,
      smallGradientLossIntegral d (F θ) K β≤ε := by
  obtain ⟨a,M,H,ha,hM,hH,hLower,hGradBound,hHessBound⟩ := compact_actual_C2_jets_bounds d F K hK h₀ h₁ h₂ hpos
  intro ε hε
  by_contra hNo
  push_neg at hNo
  let β : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  have hβp (n : ℕ) : 0<β n := by dsimp [β];positivity
  have hβ : Tendsto β atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose θ hθ using (fun n => hNo (β n) (hβp n))
  obtain ⟨p,hp,φ,hφ,hpLim⟩ := (isCompact_univ : IsCompact (univ : Set Θ)).tendsto_subseq
    (fun n => mem_univ (θ n))
  have hG (x : Ambient d) (hx : x∈K) :
      Tendsto (fun n => gradient (F (θ (φ n))) x) atTop (𝓝 (gradient (F p) x)) := by
    have hPair : Tendsto (fun n => (θ (φ n),(⟨x,hx⟩ : K))) atTop (𝓝 (p,(⟨x,hx⟩ : K))) :=
      hpLim.prodMk_nhds tendsto_const_nhds
    exact (h₁.tendsto _).comp hPair
  have hHs (x : Ambient d) (hx : x∈K) :
      Tendsto (fun n => rawHessian (F (θ (φ n))) x) atTop (𝓝 (rawHessian (F p) x)) := by
    have hPair : Tendsto (fun n => (θ (φ n),(⟨x,hx⟩ : K))) atTop (𝓝 (p,(⟨x,hx⟩ : K))) :=
      hpLim.prodMk_nhds tendsto_const_nhds
    exact (h₂.tendsto _).comp hPair
  have hLim := smallGradientLoss_tendsto_zero_of_local_C2_convergence d (fun n => F (θ (φ n))) (F p) U K hU hK hKU
    (fun n => hF (θ (φ n))) (hF p) a M H ha hM hH
    (fun n => hLower (θ (φ n))) (fun n => hGradBound (θ (φ n))) (fun n => hHessBound (θ (φ n)))
    hG hHs (fun n => β (φ n)) (hβ.comp hφ.tendsto_atTop)
  obtain ⟨n,hn⟩ := Filter.Eventually.exists ((tendsto_order.mp hLim).2 ε hε)
  linarith [hθ (φ n)]

end HarmonicMeasure.Contact

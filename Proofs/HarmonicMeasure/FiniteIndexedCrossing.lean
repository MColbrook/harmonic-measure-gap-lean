module

public import HarmonicMeasure.FiniteAnnularCrossing

@[expose] public section


/-! A genuinely finite indexed family of compact targets and radii. The
terminal radius is exactly four times the last selected radius. The proof
uses no geometry beyond the finite selected family and no dummy target
with assumed positive capacity. -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Metric
open HarmonicMeasure.Reduction HarmonicMeasure.Potential HarmonicMeasure.Approximation
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Heat
open MarkovProcess

theorem brownian_finite_indexed_capacity_crossing (d : ℕ) (hd : 3 ≤ d)
    (K : Set (Ambient d)) (hK : IsClosed K) (c : Ambient d)
    (N : ℕ) (hN : 0 < N) (R : Fin N → ℝ) (hR : ∀ i,0 < R i)
    (hRS : ∀ i j,i < j → 4*R i ≤ R j)
    (A : Fin N → Set (Ambient d)) (hA : ∀ i,IsCompact (A i))
    (hAK : ∀ i,A i⊆K) (hAball : ∀ i,A i⊆Metric.closedBall c (R i/4))
    (x : Ambient d) (hx : x∈Metric.ball c (R ⟨0,hN⟩)) :
    (brownianMotionE x {ω | ContinuousPath.exitTime
      (Metric.ball c (4*R ⟨N-1,by omega⟩)) ω < ContinuousPath.exitTime Kᶜ ω}).toReal ≤
      Real.exp (-annularSurvivalConstant d*
        ∑ i : Fin N,(newtonianCapacityOn d (A i)).toReal/(R i)^(d-2)) := by
  let last : Fin N := ⟨N-1,by omega⟩
  let R' : ℕ → ℝ := fun n => if hn : n < N then R ⟨n,hn⟩ else 4*R last
  let A' : ℕ → Set (Ambient d) := fun n => if hn : n < N then A ⟨n,hn⟩ else ∅
  have hRp (n : ℕ) (_hn : n ≤ N) : 0 < R' n := by
    dsimp only [R']
    split_ifs with hn
    · exact hR _
    · exact mul_pos (by norm_num) (hR last)
  have hRStep (n : ℕ) (hn : n < N) : 4*R' n ≤ R' (n+1) := by
    by_cases hnext : n+1 < N
    · simp only [R',dif_pos hn,dif_pos hnext]
      exact hRS ⟨n,hn⟩ ⟨n+1,hnext⟩ (by change n < n+1;omega)
    · have hlast : (⟨n,hn⟩ : Fin N)=last := Fin.ext (by dsimp only [last];omega)
      simp only [R',dif_pos hn,dif_neg hnext,hlast,le_refl]
  have hAc (n : ℕ) (hn : n < N) : IsCompact (A' n) := by
    simpa only [A',dif_pos hn] using hA ⟨n,hn⟩
  have hAsub (n : ℕ) (hn : n < N) : A' n⊆K := by
    simpa only [A',dif_pos hn] using hAK ⟨n,hn⟩
  have hAb (n : ℕ) (hn : n < N) : A' n⊆Metric.closedBall c (R' n/4) := by
    simpa only [A',R',dif_pos hn] using hAball ⟨n,hn⟩
  have hx' : x∈Metric.ball c (R' 0) := by simpa only [R',dif_pos hN] using hx
  have hBound := brownian_finite_capacity_band_crossing d hd K hK c N R' hRp hRStep A' hAc hAsub hAb x hx'
  have hSum : (∑ j∈Finset.range N,(newtonianCapacityOn d (A' j)).toReal/(R' j)^(d-2))=
      ∑ i : Fin N,(newtonianCapacityOn d (A i)).toReal/(R i)^(d-2) := by
    apply Finset.sum_bij (fun n hn => (⟨n,Finset.mem_range.mp hn⟩ : Fin N))
    · intro n hn
      exact Finset.mem_univ _
    · intro n hn m hm heq
      exact Fin.mk.inj heq
    · intro i hi
      exact ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩
    · intro n hn
      simp only [A',R',dif_pos (Finset.mem_range.mp hn)]
  rw [hSum] at hBound
  have hTerminal : R' N=4*R last := by simp only [R',dif_neg (Nat.lt_irrefl N)]
  simpa only [hTerminal,last] using hBound

end HarmonicMeasure.Heat

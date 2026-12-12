module

public import HarmonicMeasure.DyadicCubes

@[expose] public section


/-! Exact 2^d children of the literal half-open dyadic cubes and their actual
measure partition. Zero-measure children and cubes at grid boundaries are
retained. The small-child bound is the conditional-mass estimate used in the
capacity-rich-scale proof. -/
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal NNReal
namespace HarmonicMeasure.Approximation

def dyadicChild {d : ℕ} (a : Fin d → ℤ) (e : Fin d → Fin 2) : Fin d → ℤ :=
  fun i => 2*a i+(e i : ℕ)

 theorem dyadicChild_injective {d : ℕ} (a : Fin d → ℤ) : Injective (dyadicChild a) := by
  intro e f hef
  funext i
  apply Fin.ext
  have hi := congrFun hef i
  change 2*a i+(e i : ℕ)=2*a i+(f i : ℕ) at hi
  omega

 theorem dyadicChild_parent {d : ℕ} (a : Fin d → ℤ) (e : Fin d → Fin 2) :
    (fun i => dyadicChild a e i/2)=a := by
  funext i
  have hi := (e i).isLt
  dsimp [dyadicChild]
  omega

 theorem exists_dyadicIndex_child (d j : ℕ) (x : GridSpace d) :
    ∃ e : Fin d → Fin 2,dyadicIndex d (j+1) x=dyadicChild (dyadicIndex d j x) e := by
  let b := dyadicIndex d (j+1) x
  have hnon (i : Fin d) : 0≤b i%2 := Int.emod_nonneg _ (by norm_num)
  have hlt (i : Fin d) : b i%2<2 := Int.emod_lt_of_pos _ (by norm_num)
  let e : Fin d → Fin 2 := fun i => ⟨(b i%2).toNat,by have h1 := hlt i;have h2 := hnon i;omega⟩
  refine ⟨e,?_⟩
  funext i
  have hp := dyadicIndex_parent d j x i
  have ht := Int.emod_add_ediv_mul (b i) 2
  have he : ((e i : ℕ) : ℤ)=b i%2 := Int.toNat_of_nonneg (hnon i)
  change b i=2*dyadicIndex d j x i+(e i : ℕ)
  change b i/2=dyadicIndex d j x i at hp
  omega

 theorem dyadicCube_child_subset (d j : ℕ) (a : Fin d → ℤ) (e : Fin d → Fin 2) :
    dyadicCube d (j+1) (dyadicChild a e)⊆dyadicCube d j a := by
  simpa only [dyadicChild_parent] using dyadicCube_subset_parent d j (dyadicChild a e)

 theorem dyadicCube_eq_iUnion_children (d j : ℕ) (a : Fin d → ℤ) :
    dyadicCube d j a=⋃ e : Fin d → Fin 2,dyadicCube d (j+1) (dyadicChild a e) := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he⟩ := exists_dyadicIndex_child d j x
    exact Set.mem_iUnion.mpr ⟨e,by change dyadicIndex d (j+1) x=dyadicChild a e;rw [he,hx]⟩
  · intro hx
    obtain ⟨e,he⟩ := Set.mem_iUnion.mp hx
    exact dyadicCube_child_subset d j a e he

 theorem dyadicCube_children_disjoint (d j : ℕ) (a : Fin d → ℤ) :
    Pairwise (Disjoint on (fun e : Fin d → Fin 2 => dyadicCube d (j+1) (dyadicChild a e))) := by
  intro e f hef
  exact dyadicCube_disjoint d (j+1) (fun h => hef (dyadicChild_injective a h))

 theorem sum_measure_dyadic_children (d j : ℕ) (a : Fin d → ℤ)
    (μ : Measure (GridSpace d)) :
    (∑ e : Fin d → Fin 2,μ (dyadicCube d (j+1) (dyadicChild a e)))=μ (dyadicCube d j a) := by
  rw [dyadicCube_eq_iUnion_children]
  rw [measure_iUnion (dyadicCube_children_disjoint d j a)
    (fun e => measurableSet_dyadicCube d (j+1) (dyadicChild a e)),tsum_fintype]

 theorem measure_small_dyadic_children_le (d j : ℕ) (a : Fin d → ℤ)
    (μ : Measure (GridSpace d)) (β : ℝ≥0∞) :
    μ (⋃ e : Fin d → Fin 2,
      if μ (dyadicCube d (j+1) (dyadicChild a e))<β*μ (dyadicCube d j a)
      then dyadicCube d (j+1) (dyadicChild a e) else ∅)≤
      (2 : ℝ≥0∞)^d*β*μ (dyadicCube d j a) := by
  calc
    _ ≤ ∑' e : Fin d → Fin 2,μ (if μ (dyadicCube d (j+1) (dyadicChild a e))<
        β*μ (dyadicCube d j a) then dyadicCube d (j+1) (dyadicChild a e) else ∅) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin d → Fin 2,β*μ (dyadicCube d j a) := by
      apply ENNReal.tsum_le_tsum
      intro e
      split_ifs with h
      · exact h.le
      · simp
    _ = _ := by simp [tsum_fintype,mul_assoc]

end HarmonicMeasure.Approximation

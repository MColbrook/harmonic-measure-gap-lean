module

public import HarmonicMeasure.PhysicalIndexIdentity
public import HarmonicMeasure.PhysicalMeshBounds
public import HarmonicMeasure.CoarseScales

@[expose] public section


/-! Literal fine/coarse entropy labels and scales of the actual physical mesh.
No logarithmic-scale or band-ratio conclusion is assumed; every one follows
from the actual dyadic last level, coarse mesh, and preserved mesh values. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
set_option maxHeartbeats 1000000

theorem dyadicRadius_eq_real_rpow (j : ℕ) : dyadicRadius j=(2 : ℝ)^(-(j : ℝ)) := by
  dsimp only [dyadicRadius]
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,div_pow,one_pow,one_div]

theorem exists_physical_entropy_index_data
    (d n M bw J C0 : ℕ) (E F D : Set (GridSpace d))
    (V : Fin J → Set (GridSpace d)) (δ : ℝ) (k : NNReal) (h : Fin J → NNReal)
    (Q : FiniteMeshAssignment E D k)
    (e : Fin Q.card ≃ ApproximationIndex E F J V h δ k)
    (hMesh : ∀ a : Fin Q.card,Q.mesh a=approximationMesh E F J V h δ k (e a))
    (hPhysical : ∀ i,h i=physicalBandMesh n M bw i) (hk : k=coarseMesh n)
    (hnM : n ≤ M) (hM : M ≤ C0*n) (hbw : 0 < bw) (η : ℝ)
    (hBand : (bw : ℝ) ≤ η*(n : ℝ)+2) :
    ∃ fine : Finset (Fin Q.card),∃ level scale : Fin Q.card → ℝ,
      (∀ a,a∈fine ↔ ∃ i v,e a=Sum.inl ⟨i,v⟩) ∧
      (∀ a∈fine,∃ i v,e a=Sum.inl ⟨i,v⟩ ∧
        level a=(physicalBandLastLevel n M bw i : ℝ) ∧ scale a=physicalBandLargeRadius n bw i) ∧
      (∀ a∈fine,(n : ℝ) ≤ level a ∧ level a ≤ (C0 : ℝ)*(n : ℝ)) ∧
      (∀ a∈fine,(Q.mesh a : ℝ)=(2 : ℝ)^(-level a)) ∧
      (∀ a∉fine,(Q.mesh a : ℝ)=(2 : ℝ)^(-Real.sqrt (n : ℝ))) ∧
      (∀ a∈fine,0 < scale a) ∧
      (∀ a∈fine,scale a/(Q.mesh a : ℝ) ≤ (2 : ℝ)^(η*(n : ℝ)+2)) := by
  let fine := Finset.univ.filter (fun a : Fin Q.card => ∃ i v,e a=Sum.inl ⟨i,v⟩)
  let level := fun a : Fin Q.card => (e a).elim
    (fun p => (physicalBandLastLevel n M bw p.1 : ℝ)) (fun _ => 0)
  let scale := fun a : Fin Q.card => (e a).elim
    (fun p => physicalBandLargeRadius n bw p.1) (fun _ => 1)
  have hFine (a : Fin Q.card) : a∈fine ↔ ∃ i v,e a=Sum.inl ⟨i,v⟩ := by
    simp only [fine,Finset.mem_filter,Finset.mem_univ,true_and]
  have hData (a : Fin Q.card) (ha : a∈fine) : ∃ i v,e a=Sum.inl ⟨i,v⟩ ∧
      level a=(physicalBandLastLevel n M bw i : ℝ) ∧ scale a=physicalBandLargeRadius n bw i := by
    obtain ⟨i,v,hTag⟩ := (hFine a).mp ha
    exact ⟨i,v,hTag,by simp only [level,hTag,Sum.elim_inl],by simp only [scale,hTag,Sum.elim_inl]⟩
  refine ⟨fine,level,scale,hFine,hData,?_,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,v,hTag,hLevel,hScale⟩ := hData a ha
    rw [hLevel]
    have hPos : 0 < (i.val+1)*bw := Nat.mul_pos (Nat.succ_pos _) hbw
    have hLow : n ≤ physicalBandLastLevel n M bw i := by
      dsimp only [physicalBandLastLevel]
      omega
    have hHigh : physicalBandLastLevel n M bw i ≤ C0*n := (min_le_left _ _).trans hM
    constructor <;> exact_mod_cast (by assumption)
  · intro a ha
    obtain ⟨i,v,hTag,hLevel,hScale⟩ := hData a ha
    rw [hLevel,hMesh a,hTag]
    change (h i : ℝ)=(2 : ℝ)^(-((physicalBandLastLevel n M bw i : ℕ) : ℝ))
    rw [hPhysical i]
    exact dyadicRadius_eq_real_rpow _
  · intro a ha
    rcases hTag : e a with p | v
    · exact False.elim (ha ((hFine a).mpr ⟨p.1,p.2,hTag⟩))
    · rw [hMesh a,hTag]
      change (k : ℝ)=(2 : ℝ)^(-Real.sqrt (n : ℝ))
      rw [hk]
      rfl
  · intro a ha
    obtain ⟨i,v,hTag,hLevel,hScale⟩ := hData a ha
    rw [hScale]
    exact dyadicRadius_pos _
  · intro a ha
    obtain ⟨i,v,hTag,hLevel,hScale⟩ := hData a ha
    rw [hScale,hMesh a,hTag]
    change physicalBandLargeRadius n bw i/(h i : ℝ) ≤ _
    rw [hPhysical i]
    change physicalBandLargeRadius n bw i/physicalBandSmallRadius n M bw i ≤ _
    exact physicalBand_radius_ratio n M bw i η hBand

end HarmonicMeasure.Approximation

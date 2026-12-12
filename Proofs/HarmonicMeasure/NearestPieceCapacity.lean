module

public import HarmonicMeasure.PieceCapacityWitness
public import HarmonicMeasure.FiniteNearestAssignment

@[expose] public section


/-! Capacity transfer with the literal nearest-centre assignment. The
actual mesh-ball cover constructs every source cell; no discrete energy
bound or desired source/target capacity comparison is an input. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

theorem nearest_piece_capacity_lower (d : ℕ) (hd : 3 ≤ d)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A K : Set (Euclidean d)) (hA : IsCompact A) (hK : IsCompact K)
    (z : I → Euclidean d) (h : NNReal) (hh : h≠0)
    (hCover : ∀ x∈A,∃ i : I,dist x (z i) ≤ (h : ℝ))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (f : I → (Euclidean d →ᵈ Euclidean d))
    (hscale : ∀ i,Dilation.ratio (f i)=h/L)
    (hsep : ∀ i j,i≠j → (h : ℝ) ≤ dist (z i) (z j))
    (hImage : ∀ i,∀ x∈K,dist (f i x) (z i) ≤ (h : ℝ)/(2*(L : ℝ)))
    (β : ProbabilityMeasure (Euclidean d))
    (hβK : (β : Measure (Euclidean d)) Kᶜ=0)
    (hβE : rieszEnergy (d-2) (β : Measure (Euclidean d))≠⊤) :
    newtonianCapacityOn d A/
      ((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(L : ENNReal)^(d-2)*
        rieszEnergy (d-2) (β : Measure (Euclidean d))) ≤
      newtonianCapacityOn d (⋃ i,f i '' K) := by
  apply local_capacity_lower_of_dilation_pieces d hd A K hA hK
    (finiteNearestCell A z) (measurableSet_finiteNearestCell A hA.measurableSet z)
    (finiteNearestCell_disjoint A z) ?_ z (fun _ => h) (fun _ => hh)
    (finiteNearestCell_subset_ball A z (h : ℝ) hCover) L hL f hscale
    (fun i j hij => by simpa only [max_self] using hsep i j hij) hImage β hβK hβE
  rw [iUnion_finiteNearestCell A z (h : ℝ) hCover]

theorem nearest_piece_capacity_lower_scaled (d : ℕ) (hd : 3 ≤ d)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A K : Set (Euclidean d)) (hA : IsCompact A) (hK : IsCompact K)
    (z : I → Euclidean d) (h : NNReal) (hh : h≠0)
    (hCover : ∀ x∈A,∃ i : I,dist x (z i) ≤ (h : ℝ))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (f : I → (Euclidean d →ᵈ Euclidean d))
    (hscale : ∀ i,Dilation.ratio (f i)=h/L)
    (hsep : ∀ i j,i≠j → (h : ℝ) ≤ dist (z i) (z j))
    (hImage : ∀ i,∀ x∈K,dist (f i x) (z i) ≤ (h : ℝ)/(2*(L : ℝ)))
    (β : ProbabilityMeasure (Euclidean d))
    (hβK : (β : Measure (Euclidean d)) Kᶜ=0)
    (B : NNReal) (hβE : rieszEnergy (d-2) (β : Measure (Euclidean d)) ≤ (B : ENNReal)) :
    newtonianCapacityOn d A/
      (((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal))*(L : ENNReal)^(d-2)) ≤
      newtonianCapacityOn d (⋃ i,f i '' K) := by
  have hβFin : rieszEnergy (d-2) (β : Measure (Euclidean d))≠⊤ :=
    ne_of_lt (hβE.trans_lt ENNReal.coe_lt_top)
  have hb := nearest_piece_capacity_lower d hd A K hA hK z h hh hCover L hL f hscale hsep hImage β hβK hβFin
  have hLone : (1 : ENNReal) ≤ (L : ENNReal) := by exact_mod_cast (show (1 : NNReal) ≤ L by linarith)
  have hLp : (1 : ENNReal) ≤ (L : ENNReal)^(d-2) := one_le_pow₀ hLone
  have hM : (6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(L : ENNReal)^(d-2)*rieszEnergy (d-2) (β : Measure (Euclidean d)) ≤
      ((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal))*(L : ENNReal)^(d-2) := by
    calc
      _ ≤ (6 : ENNReal)^(d-2)*(L : ENNReal)^(d-2)+
          (2 : ENNReal)^(d-2)*(L : ENNReal)^(d-2)*(B : ENNReal) :=
        add_le_add (by simpa only [mul_one] using mul_le_mul' (le_rfl : (6 : ENNReal)^(d-2) ≤ _) hLp)
          (mul_le_mul' le_rfl hβE)
      _ = _ := by ring
  apply le_trans _ hb
  change newtonianCapacityOn d A*(_⁻¹) ≤ newtonianCapacityOn d A*(_⁻¹)
  exact mul_le_mul' le_rfl (ENNReal.inv_le_inv.mpr hM)

end HarmonicMeasure.Approximation

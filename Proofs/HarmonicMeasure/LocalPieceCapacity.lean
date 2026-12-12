module

public import HarmonicMeasure.NearestPieceCapacity

@[expose] public section


/-! A literal local union of existing pieces, selected by their centres.
The true nearest mesh cover yields its capacity lower bound. Compactness,
containment in the global piece union and the precise radius enlargement
are proved together, for use as actual annular Brownian targets. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

def localPieceUnion (d : ℕ) {I : Type*} (K : Set (Euclidean d))
    (z : I → Euclidean d) (f : I → (Euclidean d →ᵈ Euclidean d))
    (c : Euclidean d) (r h : ℝ) : Set (Euclidean d) :=
  ⋃ i : {i : I // dist (z i) c ≤ r+h},f i.val '' K

theorem localPieceUnion_properties (d : ℕ) (hd : 3 ≤ d)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A K : Set (Euclidean d)) (hA : IsCompact A) (hK : IsCompact K)
    (c : Euclidean d) (r : ℝ) (hAball : A⊆Metric.closedBall c r)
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
    IsCompact (localPieceUnion d K z f c r (h : ℝ)) ∧
      localPieceUnion d K z f c r (h : ℝ)⊆⋃ i,f i '' K ∧
      localPieceUnion d K z f c r (h : ℝ)⊆Metric.closedBall c (r+2*(h : ℝ)) ∧
      newtonianCapacityOn d A/
        (((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(B : ENNReal))*(L : ENNReal)^(d-2)) ≤
        newtonianCapacityOn d (localPieceUnion d K z f c r (h : ℝ)) := by
  let J := {i : I // dist (z i) c ≤ r+(h : ℝ)}
  letI : Fintype J := Fintype.ofFinite J
  have hLocalCover : ∀ x∈A,∃ i : J,dist x (z i.val) ≤ (h : ℝ) := by
    intro x hx
    obtain ⟨i,hi⟩ := hCover x hx
    have hzi : dist (z i) c ≤ r+(h : ℝ) := by
      calc
        _ ≤ dist (z i) x+dist x c := dist_triangle _ _ _
        _ ≤ (h : ℝ)+r := add_le_add (by simpa only [dist_comm] using hi) (hAball hx)
        _ = _ := add_comm _ _
    exact ⟨⟨i,hzi⟩,hi⟩
  refine ⟨?_,?_,?_,?_⟩
  · change IsCompact (⋃ i : J,f i.val '' K)
    exact isCompact_iUnion (fun i => hK.image (Dilation.lipschitzWith (f := f i.val)).continuous)
  · intro x hx
    change x∈⋃ i : J,f i.val '' K at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i.val,hi⟩
  · have hLreal : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hDen : 0 < 2*(L : ℝ) := by linarith
    have hfrac : (h : ℝ)/(2*(L : ℝ)) ≤ h := by
      apply (div_le_iff₀ hDen).mpr
      have hp := mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2*(L : ℝ) by linarith) h.coe_nonneg
      nlinarith only [hp]
    intro x hx
    change x∈⋃ i : J,f i.val '' K at hx
    obtain ⟨i,y,hy,rfl⟩ := mem_iUnion.mp hx
    change dist (f i.val y) c ≤ r+2*(h : ℝ)
    calc
      _ ≤ dist (f i.val y) (z i.val)+dist (z i.val) c := dist_triangle _ _ _
      _ ≤ (h : ℝ)/(2*(L : ℝ))+(r+(h : ℝ)) := add_le_add (hImage i.val y hy) i.property
      _ ≤ _ := by linarith only [hfrac]
  · exact nearest_piece_capacity_lower_scaled d hd A K hA hK
      (fun i : J => z i.val) h hh hLocalCover L hL (fun i : J => f i.val)
      (fun i => hscale i.val)
      (fun i j hij => hsep i.val j.val (fun he => hij (Subtype.ext he)))
      (fun i x hx => hImage i.val x hx) β hβK B hβE

end HarmonicMeasure.Approximation

module

public import HarmonicMeasure.PieceMixtureEnergy
public import NewtonianEquilibrium

@[expose] public section


/-! Actual local capacity transfer to a finite union of genuine pieces.
The witness is a finite mixture of the actual dilation images of the fixed
finite-energy base probability. Source equilibrium, full mixture mass,
support and both energy parts are derived, not supplied as conclusions. -/
noncomputable section
open Set Filter Function MeasureTheory Metric
open HarmonicMeasure.Potential
open scoped ENNReal NNReal Topology BigOperators Classical
namespace HarmonicMeasure.Approximation

theorem local_capacity_lower_of_dilation_pieces (d : ℕ) (hd : 3 ≤ d)
    {I : Type*} [Fintype I] [DecidableEq I]
    (A K : Set (Euclidean d)) (hA : IsCompact A) (hK : IsCompact K)
    (C : I → Set (Euclidean d)) (hC : ∀ i,MeasurableSet (C i))
    (hDis : Pairwise (Disjoint on C)) (hCover : A⊆⋃ i,C i)
    (z : I → Euclidean d) (m : I → NNReal) (hm : ∀ i,m i≠0)
    (hCell : ∀ i,C i⊆Metric.closedBall (z i) (m i : ℝ))
    (L : NNReal) (hL : (2 : NNReal) ≤ L)
    (f : I → (Euclidean d →ᵈ Euclidean d))
    (hscale : ∀ i,Dilation.ratio (f i)=m i/L)
    (hsep : ∀ i j,i≠j → max (m i : ℝ) (m j : ℝ) ≤ dist (z i) (z j))
    (hImage : ∀ i,∀ x∈K,dist (f i x) (z i) ≤ (m i : ℝ)/(2*(L : ℝ)))
    (β : ProbabilityMeasure (Euclidean d))
    (hβK : (β : Measure (Euclidean d)) Kᶜ=0)
    (hβE : rieszEnergy (d-2) (β : Measure (Euclidean d))≠⊤) :
    newtonianCapacityOn d A/
      ((6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(L : ENNReal)^(d-2)*
        rieszEnergy (d-2) (β : Measure (Euclidean d))) ≤
      newtonianCapacityOn d (⋃ i,f i '' K) := by
  letI : NeZero d := ⟨by omega⟩
  by_cases hcap : newtonianCapacityOn d A=0
  · rw [hcap,ENNReal.zero_div]
    exact bot_le
  obtain ⟨μ,hμA,hμI⟩ := exists_ambient_newtonian_equilibrium d A hA
    (nonempty_of_newtonianCapacityOn_ne_zero d A hcap)
  let ν : I → ProbabilityMeasure (Euclidean d) := fun i => ProbabilityMeasure.map β (f i)
  let T := ⋃ i,f i '' K
  have hf (i : I) : Measurable (f i) := (Dilation.lipschitzWith (f := f i)).continuous.measurable
  have hTcompact : IsCompact T := isCompact_iUnion (fun i => hK.image (Dilation.lipschitzWith (f := f i)).continuous)
  have hT : MeasurableSet T := hTcompact.measurableSet
  have hνT (i : I) : (ν i : Measure (Euclidean d)) Tᶜ=0 := by
    change (β : Measure (Euclidean d)).map (f i) Tᶜ=0
    rw [Measure.map_apply (hf i) hT.compl]
    apply measure_mono_null _ hβK
    intro x hx hmem
    exact hx (mem_iUnion.mpr ⟨i,⟨x,hmem,rfl⟩⟩)
  have hνBall (i : I) : (ν i : Measure (Euclidean d))
      (Metric.closedBall (z i) ((m i : ℝ)/(2*(L : ℝ))))ᶜ=0 := by
    change (β : Measure (Euclidean d)).map (f i) _=0
    rw [Measure.map_apply (hf i) isClosed_closedBall.measurableSet.compl]
    exact measure_mono_null (fun x hx hmem => hx (hImage i x hmem)) hβK
  have hUnion : MeasurableSet (⋃ i,C i) := MeasurableSet.iUnion hC
  have hμUnion : (μ : Measure (Euclidean d)) (⋃ i,C i)ᶜ=0 :=
    measure_mono_null (compl_subset_compl.mpr hCover) hμA
  have hFull : (μ : Measure (Euclidean d)) (⋃ i,C i)=1 := by
    simpa only [hμUnion,add_zero,measure_univ] using
      (measure_add_measure_compl (μ := (μ : Measure (Euclidean d))) hUnion)
  let σ : ProbabilityMeasure (Euclidean d) :=
    ⟨finiteRieszMixture (fun i => (μ : Measure (Euclidean d)) (C i)) ν,
      cell_mixture_probability (μ : Measure (Euclidean d)) C hC hDis hFull ν⟩
  have hσT : (σ : Measure (Euclidean d)) Tᶜ=0 :=
    finiteRieszMixture_carried _ ν T hT hνT
  let M := (6 : ENNReal)^(d-2)+(2 : ENNReal)^(d-2)*(L : ENNReal)^(d-2)*
    rieszEnergy (d-2) (β : Measure (Euclidean d))
  have hRiesz := dilation_piece_mixture_energy_bound (d-2) (μ : Measure (Euclidean d))
    C hC hDis z m hm hCell L hL f hscale hsep β hνBall
  have hI : newtonianEnergy d (σ : Measure (Euclidean d)) ≤ M*(newtonianCapacityOn d A)⁻¹ := by
    calc
      _ = newtonianCoefficient d*rieszEnergy (d-2) (σ : Measure (Euclidean d)) :=
        weightedRieszEnergy_eq _ _ _
      _ ≤ newtonianCoefficient d*(M*rieszEnergy (d-2) (μ : Measure (Euclidean d))) :=
        mul_le_mul' le_rfl hRiesz
      _ = M*newtonianEnergy d (μ : Measure (Euclidean d)) := by
        rw [newtonianEnergy,weightedRieszEnergy_eq]
        ac_rfl
      _ = _ := by rw [hμI]
  have hM0 : M≠0 := by dsimp only [M];positivity
  have hMt : M≠⊤ := ENNReal.add_ne_top.mpr
    ⟨by finiteness,ENNReal.mul_ne_top (by finiteness) hβE⟩
  have hInv : (M*(newtonianCapacityOn d A)⁻¹)⁻¹ ≤ newtonianCapacityOn d T := by
    simpa only [inv_inv] using ENNReal.inv_le_inv.mpr
      ((newtonianMinimum_le_energy_of_supported d T hT σ hσT).trans hI)
  have hFactor : (M*(newtonianCapacityOn d A)⁻¹)⁻¹=newtonianCapacityOn d A/M := by
    rw [ENNReal.mul_inv (Or.inl hM0) (Or.inl hMt),inv_inv,div_eq_mul_inv]
    exact mul_comm _ _
  rw [hFactor] at hInv
  exact hInv

end HarmonicMeasure.Approximation

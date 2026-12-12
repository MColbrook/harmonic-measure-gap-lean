module

public import HarmonicMeasure.ContactGeometry.ContactEndpointGraph
public import HarmonicMeasure.ContactGeometry.ContactEndpoint
public import HarmonicMeasure.Maximum.MaximumJoint
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section


/-! The actual joint contact map sends the endpoint graph to a null set.
Its interior contact image covers the positive-radius halfspace almost
everywhere, using actual compact maxima and contact rather than a selector.
-/
noncomputable section
open MeasureTheory Set Filter
open HarmonicMeasure.Reduction
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace HarmonicMeasure.Contact

def jointContactMap (d : ℕ) (v : Ambient d → ℝ) (p : ℝ × Ambient d) : ℝ × Ambient d :=
  (p.1, contactMap d v p.1 p.2)

def jointInteriorContactSet (d : ℕ) (v : Ambient d → ℝ) : Set (ℝ × Ambient d) :=
  {p | 0 < p.1 ∧ p.2 ∈ interiorContactSet d v p.1}

theorem jointContactMap_differentiableAt (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (p : ℝ × Ambient d) (hg : gradient v p.2 ≠ 0) :
    DifferentiableAt ℝ (jointContactMap d v) p := by
  have hn : DifferentiableAt ℝ (fun q : ℝ × Ambient d => normalMap d v q.2) p := by
    have hc := (normalMap_hasFDerivAt d v hv p.2 hg).differentiableAt.comp p differentiableAt_snd
    convert! hc using 1
  unfold jointContactMap contactMap
  exact differentiableAt_fst.prodMk (differentiableAt_snd.sub (differentiableAt_fst.smul hn))

theorem jointInteriorContactSet_measurable (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) : MeasurableSet (jointInteriorContactSet d v) := by
  have heq : jointInteriorContactSet d v =
      {p : ℝ × Ambient d | 0 < p.1 ∧ gradient v p.2 ≠ 0 ∧
        ENNReal.ofReal p.1 < maximalContactRadius d v p.2} := by
    ext p
    by_cases hr : 0 < p.1
    · simp only [jointInteriorContactSet, Set.mem_setOf_eq, hr, true_and]
      exact Set.ext_iff.mp (interiorContactSet_eq d v p.1 hr.le) p.2
    · simp [jointInteriorContactSet, hr]
  rw [heq]
  have hg : Measurable (fun p : ℝ × Ambient d => gradient v p.2) :=
    (smooth_gradient d v hv).continuous.measurable.comp measurable_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((hg (measurableSet_singleton (0 : Ambient d))).compl.inter
      (measurableSet_lt measurable_fst.ennreal_ofReal
        ((maximalContactRadius_measurable d v hv).comp measurable_snd)))

theorem jointContactMap_endpoint_image_null (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) :
    ((volume : Measure ℝ).prod (volume : Measure (Ambient d)))
      (jointContactMap d v '' (contactEndpointGraph d v ∩ {p | gradient v p.2 ≠ 0})) = 0 := by
  have hnull : ((volume : Measure ℝ).prod (volume : Measure (Ambient d)))
      (contactEndpointGraph d v ∩ {p | gradient v p.2 ≠ 0}) = 0 :=
    measure_mono_null Set.inter_subset_left (contactEndpointGraph_null d v hv)
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    (μ := (volume : Measure ℝ).prod (volume : Measure (Ambient d))) ?_ hnull
  intro p hp
  exact (jointContactMap_differentiableAt d v hv p hp.2).differentiableWithinAt

theorem jointContactMap_injectiveOn (d : ℕ) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0 < hessianTrace v z) :
    Set.InjOn (jointContactMap d v) (jointInteriorContactSet d v) := by
  intro p hp q hq heq
  have hFirst := congrArg Prod.fst heq
  have hr : p.1 = q.1 := hFirst
  have hx : p.2 = q.2 := by
    have hs : contactMap d v p.1 p.2 = contactMap d v p.1 q.2 := by
      have h := congrArg Prod.snd heq
      simpa only [jointContactMap, ← hr] using h
    exact contactMap_injectiveOn_interiorContactSet d v hv p.1 hp.1 htrace hp.2
      (by simpa only [hr] using hq.2) hs
  exact Prod.ext hr hx

theorem jointContactMap_image_ae (d : ℕ) (hd : 0 < d) (v : Ambient d → ℝ)
    (hv : ContDiff ℝ ∞ v) (htrace : ∀ z, 0 < hessianTrace v z) :
    ∀ᵐ p : ℝ × Ambient d ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))),
      p ∈ jointContactMap d v '' jointInteriorContactSet d v ↔ 0 < p.1 := by
  have havoid : ∀ᵐ p : ℝ × Ambient d ∂((volume : Measure ℝ).prod (volume : Measure (Ambient d))),
      p ∉ jointContactMap d v '' (contactEndpointGraph d v ∩ {p | gradient v p.2 ≠ 0}) := by
    rw [ae_iff]
    simp only [not_not]
    convert! jointContactMap_endpoint_image_null d v hv using 1
  filter_upwards [havoid] with p hno
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.1
  · intro hr
    obtain ⟨x, hx, heq, hm⟩ := ballMaximum_attained d v hv.continuous p.1 hr.le p.2
    have hg := maximizer_gradient_ne_zero d hd v hv p.1 hr p.2 x hx hm (fun z _ => htrace z)
    obtain ⟨hxS, hgn, hout, hcenter⟩ := maximizer_is_genuine_contact d hd v hv p.1 hr p.2 x hx hm
      (fun z _ => htrace z)
    have hC : p.1 ∈ contactRadii d v x := by
      refine ⟨hr, ?_, ?_⟩
      · simpa only [hcenter] using hx
      · simpa only [hcenter] using hm
    have hle := contactRadius_le_maximal d v x p.1 hC
    have hlt : ENNReal.ofReal p.1 < maximalContactRadius d v x := by
      apply lt_of_le_of_ne hle
      intro hEq
      apply hno
      refine ⟨(p.1, x), ⟨?_, hg⟩, ?_⟩
      · exact ⟨hr, hEq⟩
      · exact Prod.ext rfl hcenter.symm
    refine ⟨(p.1, x), ⟨hr, ?_⟩, ?_⟩
    · rw [interiorContactSet_eq d v p.1 hr.le]
      exact ⟨hg, hlt⟩
    · exact Prod.ext rfl hcenter.symm

end HarmonicMeasure.Contact


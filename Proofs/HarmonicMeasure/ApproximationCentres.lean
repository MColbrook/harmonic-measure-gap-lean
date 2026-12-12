module

public import HarmonicMeasure.CoarseSites
public import HarmonicMeasure.FiniteFineAvailability

@[expose] public section


/-! A genuine single finite indexed family of all actual fine and coarse sites.
The index is the disjoint sum of class-tagged actual fine sites and actual
coarse sites. Centre injectivity follows from proved geometric separation. -/
noncomputable section
open Filter Set Function MeasureTheory Metric
open scoped ENNReal NNReal Topology Classical
namespace HarmonicMeasure.Approximation
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

abbrev FineSiteIndex (E : Set X) (J : ℕ) (V : Fin J → Set X) (h : Fin J → NNReal) :=
  Σ i : Fin J,{x : X // x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val}
abbrev CoarseSiteIndex (E F : Set X) (δ : ℝ) (k : NNReal) :=
  {x : X // x∈coarseSites E F δ k}
abbrev ApproximationIndex (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (δ : ℝ) (k : NNReal) :=
  FineSiteIndex E J V h ⊕ CoarseSiteIndex E F δ k

def approximationCentre (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (δ : ℝ) (k : NNReal) : ApproximationIndex E F J V h δ k → X
  | .inl i => i.2
  | .inr z => z

def approximationMesh (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (δ : ℝ) (k : NNReal) : ApproximationIndex E F J V h δ k → NNReal
  | .inl i => h i.1
  | .inr _ => k

 theorem finite_ApproximationIndex (E F : Set X) (hE : TotallyBounded E)
    (J : ℕ) (V : Fin J → Set X) (h : Fin J → NNReal) (hh : ∀ i,h i≠0)
    (δ : ℝ) (k : NNReal) (hk : k≠0) : Finite (ApproximationIndex E F J V h δ k) := by
  letI (i : Fin J) : Fintype {x : X // x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val} :=
    (fineSites_finite E hE (extendBandSets J V) (extendBandMesh J h)
      (extendBandMesh_ne_zero J h hh) i.val).fintype
  letI : Fintype (CoarseSiteIndex E F δ k) := (coarseSites_finite E F hE δ k hk).fintype
  infer_instance

 theorem approximationMesh_ne_zero (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (hh : ∀ i,h i≠0) (δ : ℝ) (k : NNReal) (hk : k≠0) :
    ∀ a : ApproximationIndex E F J V h δ k,approximationMesh E F J V h δ k a≠0 := by
  intro a
  rcases a with a | a
  · exact hh a.1
  · exact hk

 theorem approximationCentre_mem_E (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (δ : ℝ) (k : NNReal) :
    ∀ a : ApproximationIndex E F J V h δ k,approximationCentre E F J V h δ k a∈E := by
  intro a
  rcases a with ⟨i,x,hx⟩ | ⟨x,hx⟩
  · exact (fineSites_subset_available E (extendBandSets J V) (extendBandMesh J h) i.val hx).1.1
  · exact (coarseSites_subset_available E F δ k hx).1

 theorem approximationCentre_separation (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (hanti : Antitone h) (δ : ℝ) (k : NNReal)
    (hle : ∀ i,h i≤k) (hδ : 4*(k : ℝ)≤δ)
    (hnear : ∀ (i : Fin J),∀ x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,
      ∃ u∈F,dist x u<k) :
    ∀ a b : ApproximationIndex E F J V h δ k,a≠b →
      max (approximationMesh E F J V h δ k a : ℝ) (approximationMesh E F J V h δ k b : ℝ)<
        dist (approximationCentre E F J V h δ k a) (approximationCentre E F J V h δ k b) := by
  intro a b hab
  have hthree (r : NNReal) : (r : ℝ)≤3*(r : ℝ) := by
    calc
      (r : ℝ)=1*(r : ℝ) := (one_mul _).symm
      _≤3*(r : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) r.property
  rcases a with ⟨i,x,hx⟩ | ⟨x,hx⟩
  · rcases b with ⟨j,y,hy⟩ | ⟨y,hy⟩
    · dsimp only [approximationMesh,approximationCentre]
      by_cases hij : i=j
      · subst j
        have hxy : x≠y := by
          intro he
          apply hab
          cases he
          rfl
        simpa only [extendBandMesh,dite_eq_left i.isLt,max_self] using
          fineSites_separated E (extendBandSets J V) (extendBandMesh J h) i.val hx hy hxy
      · rcases lt_or_gt_of_ne hij with hij | hij
        · have hm : (h j : ℝ)≤h i := by exact_mod_cast hanti hij.le
          rw [max_eq_left hm]
          have hd := fineSites_cross_separation E (extendBandSets J V) (extendBandMesh J h) hij hy hx
          simp only [extendBandMesh,dite_eq_left i.isLt] at hd
          rw [dist_comm y x] at hd
          exact (hthree (h i)).trans_lt (by simpa using hd)
        · have hm : (h i : ℝ)≤h j := by exact_mod_cast hanti hij.le
          rw [max_eq_right hm]
          have hd := fineSites_cross_separation E (extendBandSets J V) (extendBandMesh J h) hij hx hy
          simp only [extendBandMesh,dite_eq_left j.isLt] at hd
          exact (hthree (h j)).trans_lt (by simpa using hd)
    · dsimp only [approximationMesh,approximationCentre]
      have hm : (h i : ℝ)≤k := by exact_mod_cast hle i
      rw [max_eq_right hm]
      have hd := coarse_fine_separation E F δ k hδ y x hy (hnear i x hx)
      rw [dist_comm y x] at hd
      exact (hthree k).trans_lt hd
  · rcases b with ⟨j,y,hy⟩ | ⟨y,hy⟩
    · dsimp only [approximationMesh,approximationCentre]
      have hm : (h j : ℝ)≤k := by exact_mod_cast hle j
      rw [max_eq_left hm]
      have hd := coarse_fine_separation E F δ k hδ x y hx (hnear j y hy)
      exact (hthree k).trans_lt hd
    · have hxy : x≠y := by
        intro he
        apply hab
        cases he
        rfl
      simpa only [approximationMesh,approximationCentre,max_self] using
        coarseSites_separated E F δ k hx hy hxy

 theorem approximationCentre_injective (E F : Set X) (J : ℕ) (V : Fin J → Set X)
    (h : Fin J → NNReal) (hanti : Antitone h) (δ : ℝ) (k : NNReal)
    (hle : ∀ i,h i≤k) (hδ : 4*(k : ℝ)≤δ)
    (hnear : ∀ (i : Fin J),∀ x∈fineSites E (extendBandSets J V) (extendBandMesh J h) i.val,
      ∃ u∈F,dist x u<k) : Injective (approximationCentre E F J V h δ k) := by
  intro a b heq
  by_contra hab
  have hs := approximationCentre_separation E F J V h hanti δ k hle hδ hnear a b hab
  rw [heq,dist_self] at hs
  have hnonneg : (0 : ℝ)≤max (approximationMesh E F J V h δ k a : ℝ)
      (approximationMesh E F J V h δ k b : ℝ) := le_trans
    (approximationMesh E F J V h δ k a).property (le_max_left _ _)
  exact (not_lt_of_ge hnonneg) hs

end HarmonicMeasure.Approximation
